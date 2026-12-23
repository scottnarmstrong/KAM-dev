"""Enclose final state sensitivity for chains with basis changes.

The original derivative estimate in notes/sensitivity.tex applies separately
to each stage. The matrix carry between stages uses the verified transport of
the original epoch displacement. The distinct direct estimate needs only
the two nonlinear enclosures and the cancellation of epoch rounding.
"""
from chain import K,R,NAMES,check,up,down,checkpoint,simulate,verify,bounds
from correlated import advance
from rebase import norm,DEN
from majorants import H,V,U
from sensitivity import endpoint_map
N=K//2

def physical(Q):
    # Numerator only. Scale DEN*32, in the convention of endpoint_map.
    return [[v*(32 if k<N else 1) for k,v in enumerate(row)] for row in Q]

def numbers(paths,groups,ops,end,Q):
    prev=None;Z=None;transport=[]
    for path,g,op in zip(paths,groups,ops,strict=True):
        info=g[-1]
        Z,test=advance(checkpoint(path,info['start']),prev,Z)
        check(all(op[k]==v for k,v in test.items()),'inconsistent epoch transport')
        prev=checkpoint(path,info['through'])
        rows=g[3]
        p=bounds(rows)
        cost=sum(r['C']*(r['end']-r['start']) for r in rows)/(4*p['G'])
        transport.append((p,op,cost,R(norm(physical(Z)),DEN*32)))
    check(prev==end and Z==Q,'inconsistent terminal transport')
    return transport,endpoint_map(end,physical(Q))

def coefficient(transport,comp):
    carry=whole=R(0);history=[]
    for (p,op,k,main),s in zip(transport,comp['stages'],strict=True):
        rem=op['factor']*carry+op['residual']
        check(s['position']<R('1e-12') and p['B']>0 and p['G']>0,'linear estimates')
        dtrue=p['D']+2*p['Q']*s['position']*p['variation']['Y']
        beta=up(k*(dtrue+64*K*V),10**24)
        if beta>=1:
            return dict(feasible=False,beta=beta,stage=s['stage'])
        check(beta>0,'variation charge')
        v=(main+rem)/(1-beta)
        carry=up(rem+beta*v,10**18)
        whole=max(whole,up((1+H)*p['B']*v/p['G'],10**6))
        history.append(dict(years=s['stage'],main=main,initial_error=rem,beta=beta,
                            variation=up(v,10**8),terminal_error=carry))
    return dict(feasible=True,stages=history,coefficient=carry,
                all_times_position_upper=whole)

def summarize(rows,indices,factor):
    # Supremum over all directions with physical max norm at most one.
    row=summax=None
    for j in indices:
        a,b,v=rows[j]
        e=factor*b
        if row is None or a-e>row[0]:row=(a-e,j,e,v)
        if summax is None or a+e>summax:summax=a+e
    l,j,e,v=row
    return dict(gain=[down(max(R(0),l),10**6),up(summax,10**6)],
        witness_row=j,output_name=NAMES[1+(j%N)//3]+' '+'xyz'[j%3]+(' velocity' if j>=N else ' position'),
        row_error=up(e,10**7),sign_vector=''.join('+' if x>0 else '-' if x<0 else '0' for x in v))

def sensitivity(paths,groups,ops,end,Q,box):
    central=verify(groups,ops,0,simulate(groups,ops,0))
    tr,rows=numbers(paths,groups,ops,end,Q)
    def derivative(comp):
        details=coefficient(tr,comp)
        if details['feasible']:
            f=details['coefficient']
            details.update(position=summarize(rows,range(N),f),
               speed=summarize(rows,range(N,K),f),
               by_planet={n:summarize(rows,range(3*i,3*i+3),f) for i,n in enumerate(NAMES[1:])})
        return details
    rho=box['rho']
    diff=None;der=derivative(box)
    if rho:
        direct=(box['remainder']+central['remainder'])/rho
        err=min(direct,der['coefficient']) if der['feasible'] else direct
        both=summarize(rows,range(N),err)
        diff=dict(direct=summarize(rows,range(N),direct),direct_coefficient=direct,
                  position=both,supremum_AU=[v*rho for v in both['gain']])
    return dict(rho=rho,unit='heliocentric positions in AU and velocities in AU per Julian year',
                center_derivative=derivative(central),box_derivative=der,finite_difference=diff)
