// Local browser smoke tests for the standalone figure. No open network port.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {spawn}=require('node:child_process'),{pathToFileURL}=require('node:url');
const assert=require('node:assert/strict');
const root=fs.mkdtempSync(path.join(os.tmpdir(),'k47-view-'));
const args=['--headless','--hide-scrollbars','--disable-gpu','--disable-background-networking','--disable-extensions',
  '--disable-component-update','--no-default-browser-check','--no-first-run','--disable-sync',
  '--remote-debugging-pipe','--user-data-dir='+root,'about:blank'];
const chrome=spawn(process.env.CHROME,args,{stdio:['ignore','ignore','pipe','pipe','pipe']});
chrome.stderr.on('data',d=>{if(/FATAL/.test(String(d)))console.error(String(d).slice(0,320))});
const tasks=new Map();let seq=0,buf='',errors=[];
chrome.stdio[4].on('data',d=>{
 buf+=d.toString();
 while(buf.includes('\0')){
  let k=buf.indexOf('\0');let m=JSON.parse(buf.slice(0,k));buf=buf.slice(k+1);
  if(m.method==='Runtime.exceptionThrown') errors.push(m.params.exceptionDetails.text);
  if(tasks.has(m.id)){let [res,rej]=tasks.get(m.id);tasks.delete(m.id);m.error?rej(m.error):res(m.result)}
 }
});
function send(method,params={},sessionId=undefined){
 return new Promise((res,rej)=>{tasks.set(++seq,[res,rej]);
  chrome.stdio[3].write(JSON.stringify({id:seq,method,params,sessionId})+'\0')});
}
let done=false;
chrome.on('close',code=>{if(!done)process.exitCode=1;fs.rmSync(root,{recursive:true,force:true})});
const timer=setTimeout(()=>{console.error('timeout');chrome.kill()},60000);
chrome.on('exit',()=>clearTimeout(timer));
(async()=>{
 const {targetId}=await send('Target.createTarget',{url:'about:blank'});
 const {sessionId}=await send('Target.attachToTarget',{targetId,flatten:true});
 const request=(method,p)=>send(method,p,sessionId);
 const evaluate=async(expression)=>{
  const o=await request('Runtime.evaluate',{expression,returnByValue:true,awaitPromise:true});
  assert.equal(o.exceptionDetails,undefined,JSON.stringify(o.exceptionDetails));return o.result.value;
 };
 await request('Page.enable');await request('Runtime.enable');
 await request('Page.navigate',{url:pathToFileURL(path.resolve(__dirname,'kepler47.html')).href});
 for(let i=0;i<80;i++){
   await new Promise(r=>setTimeout(r,50));
   if(await evaluate('!!document.querySelector("#map circle")'))break;
 }
 assert.deepEqual(errors,[]);
 let shots=process.argv[2];fs.mkdirSync(shots,{recursive:true});
 for(let [w,h,mode,projection] of [[1210,980,'light',0],[390,844,'dark',90],[340,760,'light',0],[1120,960,'dark',90]]){
  await request('Emulation.setDeviceMetricsOverride',{width:w,height:h,mobile:false,deviceScaleFactor:1});
  await request('Emulation.setEmulatedMedia',{features:[{name:'prefers-color-scheme',value:mode}]});
  await evaluate("id('year').value='0';id('align').click();");
  assert.deepEqual(await evaluate("[id('dateSlider').value,id('projected').textContent,id('spatial').textContent]"),['281','0.0014 AU','0.2756 AU']);
  const e=await evaluate("id('values').textContent");
  await evaluate("id('above').click()");
  assert.equal(await evaluate("id('values').textContent"),e);
  if(projection)await evaluate("id('sky').click()");
  await evaluate('new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(()=>r(true))))');
  const data=await evaluate('({width:document.documentElement.scrollWidth,height:document.documentElement.scrollHeight,labels:[...document.querySelectorAll("svg .name")].map(x=>x.textContent),counts:[...document.querySelectorAll("svg")].map(s=>s.querySelectorAll("circle").length)})');
  assert.equal(data.width,w);assert.deepEqual(data.counts,[5,2,0]);
  assert.deepEqual(data.labels,projection===90?['A','b','d','c','A','B']:['b','d','c','A','B']);
  const shot=await request('Page.captureScreenshot',{format:'png',captureBeyondViewport:true,clip:{x:0,y:0,width:w,height:data.height,scale:1}});
  fs.writeFileSync(path.join(shots,w+'.png'),Buffer.from(shot.data,'base64'));
  console.log(w,mode,projection,data.height);
  await evaluate("id('year').value='1';id('year').onchange();id('align').click()");
  assert.deepEqual(await evaluate("[id('dateSlider').value,id('projected').textContent,id('spatial').textContent]"),['445','0.0012 AU','0.2628 AU']);
  assert.equal(await evaluate("id('dateSlider').value=0;draw();id('back').disabled"),true);
  assert.equal(await evaluate("id('forward').click();id('dateSlider').value"),'1');
  assert.equal(await evaluate("id('dateSlider').value=1024;draw();id('forward').disabled"),true);
  assert.equal(await evaluate("id('back').click();id('dateSlider').value"),'1023');
  assert.deepEqual(errors,[]);
 }
 done=true;await send('Browser.close');
})().catch(err=>{process.exitCode=1;console.error(err);chrome.kill()});
