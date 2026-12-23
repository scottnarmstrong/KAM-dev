"""Conservative integer ranges and orbital conversion slack for the SS9 kernel.

The row and scalar bounds come from the guards at the point of use. This
file checks the numerical inequalities in the range argument in PROOF.md.
"""
from fractions import Fraction as R
from majorants import P,M,N,K,U,V,CM,b,check,to_float
import json

def ranges():
    check((P,M,N,K)==(66,36,27,54),'kernel version')
    # Coefficient sizes. The constant squared distance is excluded from
    # Digits.put. It does go through Small.put and the scalar products.
    L=1<<50
    big=16*P
    check(128<=big and (big+1)*L<1<<63,'signed high digit')
    a=(big+1)*L; w=9*L; q=129*L
    f=1<<59; g=1<<49
    count=P+1
    # Products are displacement squares, d W, S_{>0} W or k S_k W.
    c0=count*max(q*q,a*w)
    c1=count*(a+w)*f
    c2=count*(a+w)*g
    c3=count*f*f
    low=c1+(c2>>50)+(c3>>60)+2
    for z in [c0,c1,c2,c3,low]:
        check(z<1<<127,'scalar convolution')
    check((c0<<60)+low<1<<191,'assembled coefficient')
    check(2*R(f*g,1<<110)+R(g*g,1<<160)<1,'dropped product ulps')
    check(8193*(1<<48)<(1<<63),'Small high digit')
    smallhi=(M+1)*8193*513*(1<<96)
    smallcross=(M+1)*(8193+513)*(1<<48)*(1<<47)
    check(smallhi+smallcross<1<<127,'Small accumulators')
    # Maxima before the next CHECK. Integer roundoff up to one whole
    # unit is permitted in each elementary bound below.
    cap={
      'distance':3*count*(128**2+1),
      'inverse_sqrt':6*(3+8192*(6**2+1)+1)+1,
      'radial_sum':3*P*P*(16*8+1)+3*P+3,
      'radial_identity':2*P*(8192*8+1)+20000000,
      'weighted_force':18*count*(128*8+1),
      'state_second':64*(P+1)*(P+2)+18*count*(128*8+1),
      'state_join':128+8*(P+2)*(P+3)//2,
      'tidal_sum':8+M*(16*512+1)+1,
      'tidal_identity':8192*512+1+8+M*(16*512+1)+1,
      'tidal_vector':(M+1)*(512*128+1),
      'tidal_matrix':8+3*(M+1)*(256*128+1),
      'tidal_assembly':26*65,
      'variation_product':(M+1)*N*(32*16+1),
      'variation_second':16*64*(M+1)*(M+2)+2000000,
      'variation_join':16+8*16*(M+2)*(M+3)//2,
      'squares_guard':1000*(8192+16*P),
      'tail_state':(129+3*(P+2))*(8193+17*P)+P+3,
      'tail_weight':(8193+17*P)*(9*count)+P+1,
      'tail_mat':(8193+17*P)*513*(M+1)+P+3,
      'tail_var':33*(M+1)*17*(M+3)+M+2,
      'elements':4*(3+4096*(4*4+1)+1)+1,
    }
    cap['radial_product']=(cap['radial_sum']//2+2)*37+1
    cap['tidal_product']=cap['tidal_sum']*37+1
    check(cap['radial_sum']<20000000,'radial recurrence')
    check(max(cap.values())<2**28,'scalar ranges')
    # In a scalar mul, |x|, |y|, |xy| are each below 2^28. Flooring
    # high limbs changes the unscaled values by at most 2^-32.
    high=(1<<60)+1
    cross=2*high*(1<<64)
    mat=((1<<28)+2)*(1<<96)+(cross>>32)+(1<<32)
    real_w=(2<<96)+(cross>>32)+(2<<32)
    check(max(cross,mat,real_w)<1<<127,'scalar products')
    # Packed 52-bit products. At most two mixed terms for each index.
    n=N*(M+1)
    check((1<<51)+(1<<50)<1<<52,'unsigned lane')
    check(2*n*(1<<52)<1<<64 and 2*n*(1<<50)<1<<63,'IFMA sums')
    check((n*(1<<104)+2*n*(1<<53)+n*(1<<101)+2*n*(1<<50))*64<1<<127,'IFMA result')
    # The complete row of the candidate has l1 norm <=2^61 on its
    # grid. The floored frame has row sum <=64*2^57+K.
    inv=(1<<86)+(1<<61)*(64*(1<<57)+K)
    check(inv<1<<127 and (1<<61)*2<1<<64,'inverse residual')
    return dict(pretest_magnitudes=cap,convolution_bits=[x.bit_length() for x in (c0,c1,c2,c3,low)],
                matrix_sum_bits=smallhi.bit_length(),inverse_sum_bits=inv.bit_length(),lane_max_terms=2*n)

def vertex():
    # Vertex error in each normalized coordinate, incl. narrowing.
    e=R('1e-15')+V
    dd=3*((128+e)*e+2*V)
    dw=3*((2+e)*e+2*V)
    dh=2*((65+e)*e+2*V)
    dl=3*((8+dh)*dh+2*V)
    dg=8*V
    dmin=R(1,16)-dd
    lmin=R(1,128)-dl
    check(dmin>R('0.06') and lmin>R('0.007'),'division margins')
    # Candidate r obeys |d*r^2-1| <= ... . Divide by sqrt(d)
    # after factoring, then add sensitivity of d^(-1/2) for d>=.06.
    check(1<4*R('.06')**3*35**2,'inverse square root derivative')
    dr=4*(b(-74)+4097*2*V)+35*dd
    dz=27*(b(-74)+2*V)+27**2*dg
    di=128*(b(-74)+2*V)+128*dl/lmin
    da=2*dr+28*dw+(3+dw)*dz+2*V
    # Computed l<4, alpha<4 and lz<=l+4V. In estimating the
    # inclination it suffices to use lz<=16+2V before the l < 4 test.
    de=4*(28*da+(4+da)*dz+2*V)+dl*(4+da)*27+2*V
    ds=128*dl+(16+2*V+dl)*di+2*V
    # Tighten the quotient lz/l using lz <= l for the true values.
    ds2=128*dl+4*(b(-74)+2*V)*128+128*dl+2*V
    check(max(da,de,min(ds,ds2))<R('1e-8'),'element slack')
    # lz/l >= 3/4 - epsilon whenever computed sin^2<.25.
    check(dh**2<lmin*(R(3,4)-R('1e-8')),'prograde sign')
    return dict(coord=e,distance_sq=dd,speed_sq=dw,momentum_component=dh,momentum_sq=dl,
                reciprocal_distance=dr,gravity_inverse=dz,inverse_axis=da,eccentricity_sq=de,
                inclination_sin_sq=min(ds,ds2))
if __name__=='__main__':
    print(json.dumps(dict(ranges=ranges(),vertex_slack=to_float(vertex())),indent=2))
