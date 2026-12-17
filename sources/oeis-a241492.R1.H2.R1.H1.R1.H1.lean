import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1
import Mathlib
/-!
A241492. Exact integral Bézout identities reduce the remaining two
cyclotomic tests to divisibility of explicit integers. Each identity
is checked by polynomial normalization in the residue ring itself.
The least pair test in the reduction deals with the surviving prime.
-/
namespace PronicElimination

set_option maxHeartbeats 3000000 in
private theorem cert8_1 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (k : (x-x^1)^2=2*(x+x^1)) : p ∣ 4 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((1)*x^7)*k - ((-4)*x^0)*h

set_option maxHeartbeats 3000000 in
private theorem cert8_3 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (k : (x-x^3)^2=2*(x+x^3)) : p ∣ 3298 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((164)*x^0 + (-222)*x^1 + (-343)*x^2 + (42)*x^3 + (466)*x^4 + (616)*x^5 + (-311)*x^6 + (240)*x^7)*k - ((-3298)*x^0 + (-328)*x^1 + (608)*x^2 + (136)*x^3 + (-311)*x^4 + (240)*x^5)*h

set_option maxHeartbeats 3000000 in
private theorem cert8_5 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (k : (x-x^5)^2=2*(x+x^5)) : p ∣ 34 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((8)*x^0 + (-5)*x^1 + (1)*x^2 + (10)*x^3 + (-2)*x^4 + (-3)*x^5 + (4)*x^6 + (6)*x^7)*k - ((-34)*x^0 + (-16)*x^1 + (18)*x^2 + (-7)*x^3 + (-19)*x^4 + (-2)*x^5 + (-2)*x^6 + (-3)*x^7 + (4)*x^8 + (6)*x^9)*h

set_option maxHeartbeats 3000000 in
private theorem cert8_7 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (k : (x-x^7)^2=2*(x+x^7)) : p ∣ 14 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((2)*x^0 + (2)*x^1 + (1)*x^2 + (-1)*x^6 + (2)*x^7)*k - ((-14)*x^0 + (-4)*x^1 + (-2)*x^2 + (1)*x^4 + (-2)*x^7 + (1)*x^8 + (-1)*x^12 + (2)*x^13)*h

set_option maxHeartbeats 3000000 in
private theorem cert8_9 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (k : (x-x^9)^2=2*(x+x^9)) : p ∣ 4 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((-1)*x^6)*k - ((-4)*x^0 + (2)*x^7 + (3)*x^8 + (-1)*x^16)*h

set_option maxHeartbeats 3000000 in
private theorem cert8_11 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (k : (x-x^11)^2=2*(x+x^11)) : p ∣ 3298 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((164)*x^0 + (42)*x^1 + (-311)*x^2 + (222)*x^3 + (-466)*x^4 + (-240)*x^5 + (-343)*x^6 + (616)*x^7)*k - ((-3298)*x^0 + (-328)*x^1 + (80)*x^2 + (664)*x^3 + (-755)*x^4 + (1154)*x^5 + (14)*x^6 + (446)*x^7 + (1723)*x^8 + (944)*x^9 + (-80)*x^10 + (-992)*x^11 + (343)*x^12 + (-616)*x^13 + (164)*x^14 + (42)*x^15 + (-311)*x^16 + (222)*x^17 + (-466)*x^18 + (-240)*x^19 + (-343)*x^20 + (616)*x^21)*h

set_option maxHeartbeats 3000000 in
private theorem cert8_13 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (k : (x-x^13)^2=2*(x+x^13)) : p ∣ 34 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((8)*x^0 + (-3)*x^1 + (-1)*x^2 + (-6)*x^3 + (-2)*x^4 + (5)*x^5 + (-4)*x^6 + (10)*x^7)*k - ((-34)*x^0 + (-16)*x^1 + (14)*x^2 + (-1)*x^3 + (11)*x^4 + (-2)*x^5 + (-12)*x^6 + (13)*x^7 + (10)*x^8 + (26)*x^9 + (-14)*x^10 + (1)*x^11 + (-11)*x^12 + (-14)*x^13 + (2)*x^14 + (-5)*x^15 + (4)*x^16 + (-10)*x^17 + (8)*x^18 + (-3)*x^19 + (-1)*x^20 + (-6)*x^21 + (-2)*x^22 + (5)*x^23 + (-4)*x^24 + (10)*x^25)*h

set_option maxHeartbeats 3000000 in
private theorem cert8_15 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (k : (x-x^15)^2=2*(x+x^15)) : p ∣ 62 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((-10)*x^0 + (-6)*x^1 + (9)*x^2 + (-8)*x^3 + (8)*x^5 + (-9)*x^6 + (6)*x^7)*k - ((-62)*x^0 + (20)*x^1 + (2)*x^2 + (-24)*x^3 + (25)*x^4 + (-8)*x^5 + (-16)*x^6 + (26)*x^7 + (41)*x^8 + (-14)*x^9 + (-2)*x^10 + (24)*x^11 + (-25)*x^12 + (8)*x^13 + (16)*x^14 + (-6)*x^15 + (-9)*x^16 + (8)*x^17 + (-8)*x^19 + (9)*x^20 + (-6)*x^21 + (-10)*x^22 + (-6)*x^23 + (9)*x^24 + (-8)*x^25 + (8)*x^27 + (-9)*x^28 + (6)*x^29)*h

private theorem bound8 {p : ℕ} (x : ZMod p) (h : x^8= -1)
    (j : ℕ) (hj : j<16) (odd : Odd j) (rel : (x-x^j)^2=2*(x+x^j)) :
    p ∣ 1431332 := by
  obtain ⟨k,rfl⟩ := odd
  have stop : k<8 := by omega
  interval_cases k
  · exact dvd_trans (cert8_1 x h rel) (by decide)
  · exact dvd_trans (cert8_3 x h rel) (by decide)
  · exact dvd_trans (cert8_5 x h rel) (by decide)
  · exact dvd_trans (cert8_7 x h rel) (by decide)
  · exact dvd_trans (cert8_9 x h rel) (by decide)
  · exact dvd_trans (cert8_11 x h rel) (by decide)
  · exact dvd_trans (cert8_13 x h rel) (by decide)
  · exact dvd_trans (cert8_15 x h rel) (by decide)

set_option maxHeartbeats 2500000 in
private theorem filter8 {p q : ℕ} (big : 1000<p) (hp : p.Prime) (_hq : q.Prime)
    (_eq : p-1=16*q) (div : p ∣ 1431332) : p=2657 ∧ q=83 := by
  rw [show 1431332 = 2*2*7*17*31*97 by decide] at div
  simp only [hp.dvd_mul,or_assoc] at div
  rcases div with d|d|d|d|d|d
  · have := Nat.le_of_dvd (by decide : 0<2) d; omega
  · have := Nat.le_of_dvd (by decide : 0<2) d; omega
  · have := Nat.le_of_dvd (by decide : 0<7) d; omega
  · have := Nat.le_of_dvd (by decide : 0<17) d; omega
  · have := Nat.le_of_dvd (by decide : 0<31) d; omega
  · have := Nat.le_of_dvd (by decide : 0<97) d; omega

set_option maxHeartbeats 3000000 in
private theorem cert16_1 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^1)^2=2*(x+x^1)) : p ∣ 4 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((1)*x^15)*k - ((-4)*x^0)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_3 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^3)^2=2*(x+x^3)) : p ∣ 123689666 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((4245950)*x^0 + (-1663616)*x^1 + (-950129)*x^2 + (1651016)*x^3 + (-3737244)*x^4 + (-446534)*x^5 + (1031153)*x^6 + (4224290)*x^7 + (2353034)*x^8 + (-5947548)*x^9 + (-9774365)*x^10 + (-777092)*x^11 + (17445512)*x^12 + (20450730)*x^13 + (-9416829)*x^14 + (14352994)*x^15)*k - ((-123689666)*x^0 + (-8491900)*x^1 + (7573182)*x^2 + (-8255258)*x^3 + (-9416829)*x^4 + (14352994)*x^5)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_5 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^5)^2=2*(x+x^5)) : p ∣ 4743554 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((3120)*x^0 + (284668)*x^1 + (-19208)*x^2 + (-268652)*x^3 + (215556)*x^4 + (-146186)*x^5 + (-487807)*x^6 + (303996)*x^7 + (-104496)*x^8 + (-120058)*x^9 + (716298)*x^10 + (532356)*x^11 + (-67648)*x^12 + (298508)*x^13 + (-520079)*x^14 + (619180)*x^15)*k - ((-4743554)*x^0 + (-6240)*x^1 + (-566216)*x^2 + (323084)*x^3 + (518096)*x^4 + (-706004)*x^5 + (-67648)*x^6 + (298508)*x^7 + (-520079)*x^8 + (619180)*x^9)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_7 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^7)^2=2*(x+x^7)) : p ∣ 67174274 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((4952392)*x^0 + (-2764132)*x^1 + (-6420653)*x^2 + (1131446)*x^3 + (3141946)*x^4 + (349478)*x^5 + (-2425089)*x^6 + (-2555524)*x^7 + (8896420)*x^8 + (11179944)*x^9 + (-1690561)*x^10 + (-1978794)*x^11 + (-2885054)*x^12 + (6014282)*x^13 + (-4715821)*x^14 + (7942536)*x^15)*k - ((-67174274)*x^0 + (-9904784)*x^1 + (10480656)*x^2 + (10077174)*x^3 + (-8683545)*x^4 + (-5152446)*x^5 + (2442990)*x^6 + (-4705128)*x^7 + (-1690561)*x^8 + (-1978794)*x^9 + (-2885054)*x^10 + (6014282)*x^11 + (-4715821)*x^12 + (7942536)*x^13)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_9 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^9)^2=2*(x+x^9)) : p ∣ 514 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((128)*x^0 + (-60)*x^1 + (-4)*x^2 + (34)*x^3 + (-32)*x^4 + (15)*x^5 + (1)*x^6 + (120)*x^7 + (8)*x^8 + (-68)*x^9 + (64)*x^10 + (-30)*x^11 + (-2)*x^12 + (17)*x^13 + (-16)*x^14 + (136)*x^15)*k - ((-514)*x^0 + (-256)*x^1 + (248)*x^2 + (-52)*x^3 + (-72)*x^4 + (98)*x^5 + (-62)*x^6 + (13)*x^7 + (-239)*x^8 + (-152)*x^9 + (8)*x^10 + (-68)*x^11 + (64)*x^12 + (-30)*x^13 + (-2)*x^14 + (17)*x^15 + (-16)*x^16 + (136)*x^17)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_11 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^11)^2=2*(x+x^11)) : p ∣ 123689666 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((4245950)*x^0 + (1651016)*x^1 + (1031153)*x^2 + (-5947548)*x^3 + (17445512)*x^4 + (14352994)*x^5 + (950129)*x^6 + (446534)*x^7 + (-2353034)*x^8 + (777092)*x^9 + (9416829)*x^10 + (-1663616)*x^11 + (-3737244)*x^12 + (4224290)*x^13 + (-9774365)*x^14 + (20450730)*x^15)*k - ((-123689666)*x^0 + (-8491900)*x^1 + (943918)*x^2 + (-411290)*x^3 + (12926249)*x^4 + (-40838572)*x^5 + (-11260476)*x^6 + (12452736)*x^7 + (57061)*x^8 + (5152602)*x^9 + (-3907218)*x^10 + (-26548466)*x^11 + (950129)*x^12 + (446534)*x^13 + (-2353034)*x^14 + (777092)*x^15 + (9416829)*x^16 + (-1663616)*x^17 + (-3737244)*x^18 + (4224290)*x^19 + (-9774365)*x^20 + (20450730)*x^21)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_13 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^13)^2=2*(x+x^13)) : p ∣ 4743554 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((3120)*x^0 + (-146186)*x^1 + (716298)*x^2 + (619180)*x^3 + (-215556)*x^4 + (120058)*x^5 + (520079)*x^6 + (-268652)*x^7 + (-104496)*x^8 + (298508)*x^9 + (19208)*x^10 + (-303996)*x^11 + (67648)*x^12 + (284668)*x^13 + (-487807)*x^14 + (532356)*x^15)*k - ((-4743554)*x^0 + (-6240)*x^1 + (295492)*x^2 + (-1578782)*x^3 + (-522062)*x^4 + (1050292)*x^5 + (-455672)*x^6 + (-920100)*x^7 + (1057383)*x^8 + (-59660)*x^9 + (-701512)*x^10 + (260092)*x^11 + (627200)*x^12 + (-445532)*x^13 + (-215556)*x^14 + (120058)*x^15 + (520079)*x^16 + (-268652)*x^17 + (-104496)*x^18 + (298508)*x^19 + (19208)*x^20 + (-303996)*x^21 + (67648)*x^22 + (284668)*x^23 + (-487807)*x^24 + (532356)*x^25)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_15 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^15)^2=2*(x+x^15)) : p ∣ 194 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((28)*x^0 + (28)*x^1 + (13)*x^2 + (2)*x^3 + (-2)*x^4 + (-2)*x^5 + (-1)*x^6 + (1)*x^10 + (-2)*x^11 + (2)*x^12 + (2)*x^13 + (-13)*x^14 + (28)*x^15)*k - ((-194)*x^0 + (-56)*x^1 + (-28)*x^2 + (2)*x^3 + (9)*x^4 + (6)*x^5 + (2)*x^6 + (-1)*x^8 + (-2)*x^11 + (5)*x^12 + (-6)*x^13 + (-2)*x^14 + (-28)*x^15 + (13)*x^16 + (2)*x^17 + (-2)*x^18 + (-2)*x^19 + (-1)*x^20 + (1)*x^24 + (-2)*x^25 + (2)*x^26 + (2)*x^27 + (-13)*x^28 + (28)*x^29)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_17 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^17)^2=2*(x+x^17)) : p ∣ 4 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((-1)*x^14)*k - ((-4)*x^0 + (2)*x^15 + (3)*x^16 + (-1)*x^32)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_19 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^19)^2=2*(x+x^19)) : p ∣ 20478274 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((1390402)*x^0 + (905184)*x^1 + (-2182705)*x^2 + (2790952)*x^3 + (-2096220)*x^4 + (255338)*x^5 + (1274993)*x^6 + (-2294738)*x^7 + (1778438)*x^8 + (-1178636)*x^9 + (-977949)*x^10 + (748324)*x^11 + (-2929792)*x^12 + (-805302)*x^13 + (-3173437)*x^14 + (4428350)*x^15)*k - ((-20478274)*x^0 + (-2780804)*x^1 + (-419966)*x^2 + (5270594)*x^3 + (-7764609)*x^4 + (6983392)*x^5 + (-2606896)*x^6 + (-2294648)*x^7 + (5864469)*x^8 + (-5851614)*x^9 + (4135710)*x^10 + (777262)*x^11 + (-2474597)*x^12 + (6607908)*x^13 + (-1319188)*x^14 + (5541572)*x^15 + (8448137)*x^16 + (7209154)*x^17 + (419966)*x^18 + (-8051398)*x^19 + (3173437)*x^20 + (-4428350)*x^21 + (1390402)*x^22 + (905184)*x^23 + (-2182705)*x^24 + (2790952)*x^25 + (-2096220)*x^26 + (255338)*x^27 + (1274993)*x^28 + (-2294738)*x^29 + (1778438)*x^30 + (-1178636)*x^31 + (-977949)*x^32 + (748324)*x^33 + (-2929792)*x^34 + (-805302)*x^35 + (-3173437)*x^36 + (4428350)*x^37)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_21 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^21)^2=2*(x+x^21)) : p ∣ 5308034 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((224208)*x^0 + (-325884)*x^1 + (-18952)*x^2 + (246868)*x^3 + (71300)*x^4 + (-104202)*x^5 + (-551679)*x^6 + (211652)*x^7 + (104304)*x^8 + (131354)*x^9 + (-753146)*x^10 + (-726076)*x^11 + (76352)*x^12 + (309484)*x^13 + (-519151)*x^14 + (639380)*x^15)*k - ((-5308034)*x^0 + (-448416)*x^1 + (875976)*x^2 + (-287980)*x^3 + (-512688)*x^4 + (104268)*x^5 + (279704)*x^6 + (999156)*x^7 + (-974983)*x^8 + (3044)*x^9 + (-158404)*x^10 + (1637646)*x^11 + (699006)*x^12 + (-878780)*x^13 + (-542616)*x^14 + (1347786)*x^15 + (3510123)*x^16 + (1087796)*x^17 + (-875976)*x^18 + (287980)*x^19 + (512688)*x^20 + (-552684)*x^21 + (-76352)*x^22 + (-309484)*x^23 + (519151)*x^24 + (-639380)*x^25 + (224208)*x^26 + (-325884)*x^27 + (-18952)*x^28 + (246868)*x^29 + (71300)*x^30 + (-104202)*x^31 + (-551679)*x^32 + (211652)*x^33 + (104304)*x^34 + (131354)*x^35 + (-753146)*x^36 + (-726076)*x^37 + (76352)*x^38 + (309484)*x^39 + (-519151)*x^40 + (639380)*x^41)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_23 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^23)^2=2*(x+x^23)) : p ∣ 67174274 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((4952392)*x^0 + (-2555524)*x^1 + (-4715821)*x^2 + (-349478)*x^3 + (2885054)*x^4 + (1131446)*x^5 + (-1690561)*x^6 + (2764132)*x^7 + (-8896420)*x^8 + (-7942536)*x^9 + (-2425089)*x^10 + (6014282)*x^11 + (-3141946)*x^12 + (1978794)*x^13 + (-6420653)*x^14 + (11179944)*x^15)*k - ((-67174274)*x^0 + (-9904784)*x^1 + (10063440)*x^2 + (6876118)*x^3 + (-4016865)*x^4 + (-6119586)*x^5 + (622162)*x^6 + (4512568)*x^7 + (-7218825)*x^8 + (20556972)*x^9 + (6988652)*x^10 + (-3092358)*x^11 + (-14453653)*x^12 + (12298174)*x^13 + (-7099534)*x^14 + (14820100)*x^15 + (38393733)*x^16 + (21084728)*x^17 + (-10063440)*x^18 + (-6876118)*x^19 + (4016865)*x^20 + (6119586)*x^21 + (-622162)*x^22 + (-14417352)*x^23 + (2425089)*x^24 + (-6014282)*x^25 + (3141946)*x^26 + (-1978794)*x^27 + (6420653)*x^28 + (-11179944)*x^29 + (4952392)*x^30 + (-2555524)*x^31 + (-4715821)*x^32 + (-349478)*x^33 + (2885054)*x^34 + (1131446)*x^35 + (-1690561)*x^36 + (2764132)*x^37 + (-8896420)*x^38 + (-7942536)*x^39 + (-2425089)*x^40 + (6014282)*x^41 + (-3141946)*x^42 + (1978794)*x^43 + (-6420653)*x^44 + (11179944)*x^45)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_25 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^25)^2=2*(x+x^25)) : p ∣ 514 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((128)*x^0 + (-68)*x^1 + (4)*x^2 + (30)*x^3 + (-32)*x^4 + (17)*x^5 + (-1)*x^6 + (-136)*x^7 + (8)*x^8 + (60)*x^9 + (-64)*x^10 + (34)*x^11 + (-2)*x^12 + (-15)*x^13 + (16)*x^14 + (120)*x^15)*k - ((-514)*x^0 + (-256)*x^1 + (264)*x^2 + (-76)*x^3 + (-56)*x^4 + (94)*x^5 + (-66)*x^6 + (19)*x^7 + (271)*x^8 + (-152)*x^9 + (-112)*x^10 + (188)*x^11 + (-132)*x^12 + (38)*x^13 + (28)*x^14 + (-47)*x^15 + (290)*x^16 + (376)*x^17 + (-264)*x^18 + (76)*x^19 + (56)*x^20 + (-94)*x^21 + (66)*x^22 + (-19)*x^23 + (-271)*x^24 + (-104)*x^25 + (-8)*x^26 + (-60)*x^27 + (64)*x^28 + (-34)*x^29 + (2)*x^30 + (15)*x^31 + (-16)*x^32 + (-120)*x^33 + (128)*x^34 + (-68)*x^35 + (4)*x^36 + (30)*x^37 + (-32)*x^38 + (17)*x^39 + (-1)*x^40 + (-136)*x^41 + (8)*x^42 + (60)*x^43 + (-64)*x^44 + (34)*x^45 + (-2)*x^46 + (-15)*x^47 + (16)*x^48 + (120)*x^49)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_27 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^27)^2=2*(x+x^27)) : p ∣ 20478274 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((1390402)*x^0 + (-2790952)*x^1 + (1274993)*x^2 + (1178636)*x^3 + (-2929792)*x^4 + (-4428350)*x^5 + (2182705)*x^6 + (255338)*x^7 + (-1778438)*x^8 + (748324)*x^9 + (3173437)*x^10 + (-905184)*x^11 + (-2096220)*x^12 + (2294738)*x^13 + (-977949)*x^14 + (805302)*x^15)*k - ((-20478274)*x^0 + (-2780804)*x^1 + (6972306)*x^2 + (-5340938)*x^3 + (-1082279)*x^4 + (7038220)*x^5 + (5926908)*x^6 + (-8793760)*x^7 + (1672029)*x^8 + (3812214)*x^9 + (-3275086)*x^10 + (-5598550)*x^11 + (4983805)*x^12 + (3287256)*x^13 + (-6685696)*x^14 + (4250636)*x^15 + (17889721)*x^16 + (3586106)*x^17 + (-6972306)*x^18 + (5340938)*x^19 + (1082279)*x^20 + (-7038220)*x^21 + (-5926908)*x^22 + (8793760)*x^23 + (-1672029)*x^24 + (-3812214)*x^25 + (3275086)*x^26 + (2817746)*x^27 + (-2182705)*x^28 + (-255338)*x^29 + (1778438)*x^30 + (-748324)*x^31 + (-3173437)*x^32 + (905184)*x^33 + (2096220)*x^34 + (-2294738)*x^35 + (977949)*x^36 + (-805302)*x^37 + (1390402)*x^38 + (-2790952)*x^39 + (1274993)*x^40 + (1178636)*x^41 + (-2929792)*x^42 + (-4428350)*x^43 + (2182705)*x^44 + (255338)*x^45 + (-1778438)*x^46 + (748324)*x^47 + (3173437)*x^48 + (-905184)*x^49 + (-2096220)*x^50 + (2294738)*x^51 + (-977949)*x^52 + (805302)*x^53)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_29 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^29)^2=2*(x+x^29)) : p ∣ 5308034 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((224208)*x^0 + (104202)*x^1 + (-753146)*x^2 + (-639380)*x^3 + (-71300)*x^4 + (131354)*x^5 + (519151)*x^6 + (-246868)*x^7 + (104304)*x^8 + (-309484)*x^9 + (18952)*x^10 + (211652)*x^11 + (-76352)*x^12 + (325884)*x^13 + (-551679)*x^14 + (726076)*x^15)*k - ((-5308034)*x^0 + (-448416)*x^1 + (15804)*x^2 + (1610494)*x^3 + (525614)*x^4 + (-496780)*x^5 + (-334008)*x^6 + (-906948)*x^7 + (1012887)*x^8 + (-455476)*x^9 + (723272)*x^10 + (-347388)*x^11 + (-404352)*x^12 + (364356)*x^13 + (-728120)*x^14 + (1429242)*x^15 + (3304203)*x^16 + (1174492)*x^17 + (-15804)*x^18 + (-1610494)*x^19 + (-525614)*x^20 + (496780)*x^21 + (334008)*x^22 + (906948)*x^23 + (-1012887)*x^24 + (455476)*x^25 + (-723272)*x^26 + (347388)*x^27 + (404352)*x^28 + (-812772)*x^29 + (71300)*x^30 + (-131354)*x^31 + (-519151)*x^32 + (246868)*x^33 + (-104304)*x^34 + (309484)*x^35 + (-18952)*x^36 + (-211652)*x^37 + (76352)*x^38 + (-325884)*x^39 + (551679)*x^40 + (-726076)*x^41 + (224208)*x^42 + (104202)*x^43 + (-753146)*x^44 + (-639380)*x^45 + (-71300)*x^46 + (131354)*x^47 + (519151)*x^48 + (-246868)*x^49 + (104304)*x^50 + (-309484)*x^51 + (18952)*x^52 + (211652)*x^53 + (-76352)*x^54 + (325884)*x^55 + (-551679)*x^56 + (726076)*x^57)*h

set_option maxHeartbeats 3000000 in
private theorem cert16_31 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (k : (x-x^31)^2=2*(x+x^31)) : p ∣ 2818 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination ((-812)*x^0 + (-52)*x^1 + (493)*x^2 + (-690)*x^3 + (314)*x^4 + (286)*x^5 + (-673)*x^6 + (544)*x^7 + (-544)*x^9 + (673)*x^10 + (-286)*x^11 + (-314)*x^12 + (690)*x^13 + (-493)*x^14 + (52)*x^15)*k - ((-2818)*x^0 + (1624)*x^1 + (-708)*x^2 + (-1038)*x^3 + (1873)*x^4 + (-1318)*x^5 + (-258)*x^6 + (1632)*x^7 + (-1761)*x^8 + (544)*x^9 + (1088)*x^10 + (-1890)*x^11 + (1245)*x^12 + (342)*x^13 + (-1694)*x^14 + (1676)*x^15 + (2221)*x^16 + (-1572)*x^17 + (708)*x^18 + (1038)*x^19 + (-1873)*x^20 + (1318)*x^21 + (258)*x^22 + (-1632)*x^23 + (1761)*x^24 + (-544)*x^25 + (-1088)*x^26 + (1890)*x^27 + (-1245)*x^28 + (-342)*x^29 + (1694)*x^30 + (-52)*x^31 + (-493)*x^32 + (690)*x^33 + (-314)*x^34 + (-286)*x^35 + (673)*x^36 + (-544)*x^37 + (544)*x^39 + (-673)*x^40 + (286)*x^41 + (314)*x^42 + (-690)*x^43 + (493)*x^44 + (-52)*x^45 + (-812)*x^46 + (-52)*x^47 + (493)*x^48 + (-690)*x^49 + (314)*x^50 + (286)*x^51 + (-673)*x^52 + (544)*x^53 + (-544)*x^55 + (673)*x^56 + (-286)*x^57 + (-314)*x^58 + (690)*x^59 + (-493)*x^60 + (52)*x^61)*h

private theorem bound16 {p : ℕ} (x : ZMod p) (h : x^16= -1)
    (j : ℕ) (hj : j<32) (odd : Odd j) (rel : (x-x^j)^2=2*(x+x^j)) :
    p ∣ 754550478431321075093764312192839462148 := by
  obtain ⟨k,rfl⟩ := odd
  have stop : k<16 := by omega
  interval_cases k
  · exact dvd_trans (cert16_1 x h rel) (by decide)
  · exact dvd_trans (cert16_3 x h rel) (by decide)
  · exact dvd_trans (cert16_5 x h rel) (by decide)
  · exact dvd_trans (cert16_7 x h rel) (by decide)
  · exact dvd_trans (cert16_9 x h rel) (by decide)
  · exact dvd_trans (cert16_11 x h rel) (by decide)
  · exact dvd_trans (cert16_13 x h rel) (by decide)
  · exact dvd_trans (cert16_15 x h rel) (by decide)
  · exact dvd_trans (cert16_17 x h rel) (by decide)
  · exact dvd_trans (cert16_19 x h rel) (by decide)
  · exact dvd_trans (cert16_21 x h rel) (by decide)
  · exact dvd_trans (cert16_23 x h rel) (by decide)
  · exact dvd_trans (cert16_25 x h rel) (by decide)
  · exact dvd_trans (cert16_27 x h rel) (by decide)
  · exact dvd_trans (cert16_29 x h rel) (by decide)
  · exact dvd_trans (cert16_31 x h rel) (by decide)

set_option maxHeartbeats 2500000 in
private theorem filter16 {p q : ℕ} (big : 1000<p) (hp : p.Prime) (hq : q.Prime)
    (eq : p-1=32*q) (div : p ∣ 754550478431321075093764312192839462148) : p=2657 ∧ q=83 := by
  rw [show 754550478431321075093764312192839462148 = 2*2*97*193*257*1409*2657*12289*12641*27361*39841*61844833 by decide] at div
  simp only [hp.dvd_mul,or_assoc] at div
  rcases div with d|d|d|d|d|d|d|d|d|d|d|d
  · have := Nat.le_of_dvd (by decide : 0<2) d; omega
  · have := Nat.le_of_dvd (by decide : 0<2) d; omega
  · have := Nat.le_of_dvd (by decide : 0<97) d; omega
  · have := Nat.le_of_dvd (by decide : 0<193) d; omega
  · have := Nat.le_of_dvd (by decide : 0<257) d; omega
  · have pp : p=1409 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp d
    have qq : q=44 := by omega
    rw [qq] at hq
    exact absurd hq (by norm_num)
  · have pp : p=2657 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp d
    omega
  · have pp : p=12289 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp d
    have qq : q=384 := by omega
    rw [qq] at hq
    exact absurd hq (by norm_num)
  · have pp : p=12641 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp d
    have qq : q=395 := by omega
    rw [qq] at hq
    exact absurd hq (by norm_num)
  · have pp : p=27361 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp d
    have qq : q=855 := by omega
    rw [qq] at hq
    exact absurd hq (by norm_num)
  · have pp : p=39841 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp d
    have qq : q=1245 := by omega
    rw [qq] at hq
    exact absurd hq (by norm_num)
  · have pp : p=61844833 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp d
    have qq : q=1932651 := by omega
    rw [qq] at hq
    exact absurd hq (by norm_num)

theorem eliminate : ∀ p q e : ℕ, 1000<p → p.Prime → q.Prime → p-1=2*e*q → (e=8 ∨ e=16) →
    ∀ u : ZMod p, u^e= -1 → ∀ j<2*e, Odd j →
      (u-u^j)^2=2*(u+u^j) → p=2657 ∧ q=83 := by
  rintro p q e big hp hq he (rfl|rfl) u hu j hj odd rel
  · exact filter8 big hp hq he (bound8 u hu j hj odd rel)
  · exact filter16 big hp hq he (bound16 u hu j hj odd rel)

theorem survivor :
    (387 : ZMod 2657)^16= -1 ∧
    ((387 : ZMod 2657)-387^7)^2=2*(387+387^7) ∧
    (6 : ZMod 2657)^1328= -1 ∧ (6 : ZMod 2657)^32=1403 := by decide +kernel

end PronicElimination

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1.H1 := PronicElimination.eliminate
