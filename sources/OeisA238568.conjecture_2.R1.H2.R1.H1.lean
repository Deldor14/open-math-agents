import OMAReductions.R_OeisA238568_conjecture_2_R1_H2_R1

/- Two witnesses per nonexceptional index for Sun's A238568. -/
-- Credit: @Deldor14
-- Source: Zhi-Wei Sun, https://oeis.org/A238568, comment (i).
namespace SunCert

-- Beyond B, up to B², a single gcd with B! detects every composite.
def prime (n : ℕ) : Bool :=
  if n ≤ 23 then decide n.Prime
  else if n ≤ 500 then decide (n.gcd (Nat.factorial 23) = 1)
  else decide (n.gcd (Nat.factorial 500) = 1)

theorem criterion (n b : ℕ) (hb : 1 < b) (lo : b < n) (hi : n < (b+1)*(b+1)) :
    n.gcd b.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hs hd
    have := Nat.sqrt_lt.mpr hi
    have e := Nat.eq_one_of_dvd_coprimes (show n.Coprime b.factorial from h) hd
      (Nat.dvd_factorial (by omega) (by omega))
    omega
  · exact fun hp => hp.coprime_factorial_of_lt lo

theorem prime_spec (n : ℕ) (hn : n ≤ 250000) : prime n = true ↔ n.Prime := by
  unfold prime
  split
  · exact decide_eq_true_iff
  split
  · rw [decide_eq_true_eq, criterion n 23 (by decide) (by omega) (by omega)]
  · rw [decide_eq_true_eq, criterion n 500 (by decide) (by omega) (by omega)]

def countFrom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => countFrom b j + if prime (b+j) then 1 else 0


theorem count_spec (b t : ℕ) (ht : b+t ≤ 250001) :
    Nat.count Nat.Prime (b+t) = Nat.count Nat.Prime b + countFrom b t := by
  induction t with
  | zero => simp [countFrom]
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), countFrom, Nat.add_assoc]
    simp only [prime_spec (b+j) (by omega)]


-- Each 16-bit field stores the count strictly below 32*j.
-- These are untrusted hints. The kernel checks the initial value and every step.
def table (j : ℕ) : ℕ :=
  (0x0cf20ced0cea0ce60ce50ce40cdf0cdc0cd80cd70cd40cd20ccf0ccb0cca0cc50cc30cbf0cbd0cb80cb30cb10caf0cac0caa0ca70ca60ca10c9e0c9c0c9a0c970c950c920c8f0c8d0c880c860c840c810c7f0c7b0c760c740c710c6d0c6b0c680c640c600c5b0c5a0c570c550c510c4f0c4d0c490c460c430c400c3d0c3a0c370c340c2e0c2a0c250c200c1c0c1a0c180c140c0f0c0f0c0d0c080c050c040c010bfe0bfd0bf80bf50bf30bef0bed0be70be50be20be00bdc0bd70bd20bce0bca0bc80bc50bc40bc20bbd0bbc0bb80bb40bb10baf0bad0bac0ba80ba40ba30ba00b9f0b9c0b980b940b910b8e0b8a0b880b840b800b7d0b7b0b780b740b6e0b6a0b660b650b620b600b5d0b5b0b580b540b500b4d0b4a0b480b430b400b3c0b390b360b320b310b2d0b2a0b280b230b1f0b1d0b1a0b160b140b100b0e0b0a0b060b020afe0afb0afa0afa0af40af00aef0aeb0ae80ae40ae20add0adc0ad70ad40ad10ace0acb0aca0ac50ac30abf0abd0ab90ab70ab40ab10aaf0aab0aa90aa60aa50aa20a9f0a9c0a9a0a960a930a8f0a8d0a8c0a8b0a870a840a810a7e0a780a740a710a6c0a680a670a630a5e0a5c0a570a550a500a4d0a4b0a470a430a3f0a3a0a360a340a320a300a2e0a2c0a290a250a210a200a1c0a190a160a140a110a0b0a050a030a0009fd09fb09f609f509f209ef09ea09e509e309df09dc09d909d509d309d009cc09cb09c709c409c309bd09ba09b909b709b209af09ab09a609a2099e099c0999099709930990098c0989098509820980097d097909740971096d096709660964095d095c0957095609540951094d094909450942093f093e093809350931092d092a092809260923091e091a0918091609130911090e090b09080906090308fe08fa08f508f408f108ee08ec08e808e408df08dd08da08d608d108cd08ca08c808c308c108be08ba08b708b208b108b108ae08a908a608a3089d08980894088f088e088b088808850880087e087a087908750873086f086d086a0867086508630862085e085c0859085508520851084f084d084a08460844083e083b083808350831082e082a082508220820081a081808140811080e08090805080107ff07fb07fa07f607f207f007ed07eb07e807e207e007de07d907d507d207cc07ca07c507c207c107bf07ba07b707b507b107b007aa07a707a307a0079c0798079707930792078e078d078807840781077f077a077807750772076d076c0768076507630761075d075a075707550751074c0748074607430741073d0738073707340730072c072707260721071c071a071607130710070d07090707070206fe06fa06f506f106ef06eb06e706e406df06dd06da06d906d506d206cf06cb06c706c506bf06ba06b706b406af06ad06aa06a406a206a0069c069606930691068e068b0688068706840680067f067b0678067606720670066d066906640661065f065c06580653064d064b0648064506420640063d0638063506320631062c0629062606220621061c061806140613060f060b0607060405fe05fc05fa05f605f305ef05ed05ea05e505e105dd05da05d605d105cd05ca05c605c305bf05bd05b905b405b105af05ac05a605a405a0059e059a05960592058f058d058705810581057d05790577057405710570056d056805650562055e055c055905550552054d054c054805450541053e0539053805340531052f052a052605230521051e051a05170513050f050b050905060503050104fc04fa04f704f404f004ec04e604e404e104dd04da04d504d104cf04cd04cb04c604c404bf04bb04b804b304af04ac04a904a604a0049f049c049904950492048b048704850480047c047a04760472046e046a046704650461045c0459045504540451044c044704450440043c04370433042f042c042a042404230421041b041904150414040f040b0407040403ff03fe03fa03f503f203ef03ee03ea03e603e103de03db03d903d603d203cd03ca03c703c303be03b803b403af03ad03aa03a903a503a103a0039c039703940392038e038c038903850380037a037903750371036c036903650363035d035903570354034f034b034a034603440342033e033803340330032b032703240321031c031903150311030e030c03090307030102fc02f802f502f102ee02ea02e302e202de02dc02d702d202ce02c902c402c202c002bc02b902b502b202ae02ad02a802a402a2029b02970291028e028b028a02860281027f027b02770272026f026b02670263025f025c025802550252024e024c02470242023e023d023702340230022d022602250222021b021802140211020d020a0206020201fe01f901f601f101eb01e701e201e001de01d901d401ce01cd01c901c401c001bd01ba01b701b301af01ad01a801a501a1019d019901940191018d0186017f017d017901770171016f016c01680165015e015901560151014d014901460144013e013801350131012b012901250121011b011901160112010d01080105010200fb00f700f200ef00e900e400de00dc00d900d600cf00cb00c600c200be00bb00b500b100ac00a700a2009d009a00960091008b00870082007e00790073006f006900640061005c00560050004c00460042003d00360030002b0025001f00180012000b0000 >>> (16*j)) % 65536

def step (j : ℕ) := table (j+1) == table j + countFrom (32*j) 32

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p i && every p i

theorem every_spec (p : ℕ → Bool) (k j : ℕ) (h : every p k = true) (hj : j < k) :
    p j = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact h.1
    exact ih h.2 lt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem steps : every step 960 = true := by decide +kernel

theorem blocks_spec (j : ℕ) (hj : j ≤ 960) :
    Nat.count Nat.Prime (32*j) = table j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    have e := every_spec step 960 k steps hj
    rw [step, beq_iff_eq] at e
    rw [Nat.mul_succ, count_spec _ _ (by omega), ih (by omega), e]

def rank (n : ℕ) := table (n/32) + countFrom (32*(n/32)) (n%32)

theorem rank_spec (n : ℕ) (hn : n ≤ 30500) :
    Nat.primeCounting n = rank (n+1) := by
  change Nat.count Nat.Prime (n+1) = _
  have h := Nat.mod_add_div (n+1) 32
  rw [Nat.add_comm] at h
  conv_lhs => rw [← h]
  rw [count_spec _ _ (by omega), blocks_spec _ (by omega), rank]

def exception (n : ℕ) :=
  [2,3,4,8,10,24,41].contains n

def good (n k : ℕ) :=
  decide (0 < k) && decide (k < n) && decide (k*n ≤ 30500) && prime (n*n - rank (k*n+1))

def checkRow (n v : ℕ) :=
  exception n || (decide (v/512 ≠ v%512) && good n (v/512) && good n (v%512))

def check : ℕ → List ℕ → Bool
  | _, [] => true
  | n, v :: vs => checkRow n v && check (n+1) vs

-- For the row indexed by n ≥ 2, encode k and l as 512*k+l.
-- Zero placeholders occur at precisely the exempt indices.
def rows : List ℕ := [
  0, 0, 0, 1540, 1027, 1027, 0, 2568, 0, 1028, 517, 515, 3080, 1545,
  1543, 3080, 514, 514, 1545, 525, 2057, 2568, 0, 4620, 1039, 2061, 1557, 2063,
  1030, 1542, 530, 2567, 2579, 8209, 3084, 2568, 1041, 4619, 14885, 0, 1032, 3597,
  1029, 515, 1550, 3599, 3079, 2054, 2571, 3099, 514, 2575, 1544, 23089, 7187, 3100,
  17444, 8762, 515, 1029, 8219, 19497, 10263, 2573, 14366, 1037, 4620, 2058, 12316, 535,
  3099, 6165, 10789, 2057, 2566, 1547, 2576, 5647, 14366, 3082, 3602, 5645, 3595, 5137,
  5135, 1049, 7699, 8722, 1039, 2061, 3088, 24127, 5136, 541, 1037, 9753, 2566, 1552,
  8212, 1542, 7710, 2065, 519, 1047, 5137, 1543, 1042, 4134, 523, 11299, 7697, 514,
  12826, 12313, 3085, 1561, 1031, 11292, 8221, 2060, 1031, 2577, 5136, 1541, 5142, 2056,
  3087, 3606, 1542, 7186, 5141, 530, 7198, 11801, 9259, 10776, 4125, 3604, 1040, 7188,
  3617, 5649, 7183, 2574, 2586, 5133, 2573, 2070, 2057, 1028, 1540, 1544, 1560, 2082,
  4109, 8210, 9235, 5132, 5132, 3079, 5648, 14397, 2071, 3116, 9249, 3613, 3594, 1028,
  3084, 1060, 3079, 12831, 5652, 3080, 14376, 3081, 3595, 10267, 529, 516, 2572, 10774,
  4114, 518, 5141, 7190, 4622, 7185, 3097, 2601, 522, 2569, 14382, 2593, 3594, 2056,
  12829, 4618, 4126, 12834, 6679, 2572, 6671, 7206, 1540, 7708, 4128, 6175, 5136, 10273,
  16431, 7718, 4630, 10774, 1036, 3080, 7192, 10775, 522, 4619, 8218, 532, 4618, 1543,
  1034, 13348, 9237, 519, 2582, 8725, 1541, 12324, 3596, 5150, 7696, 5158, 3601, 9250,
  7699, 3095, 517, 6672, 1027, 21560, 11814, 20525, 9762, 9762, 5646, 5141, 2568, 1032,
  1550, 18983, 13360, 6686, 514, 15908, 7707, 1048, 1547, 1545, 2586, 2581, 1038, 532,
  3622, 9246, 12827, 31295, 3596, 517, 2591, 23095, 2067, 6163, 5653, 6159, 518, 534,
  2584, 1557, 6157, 2596, 4628, 5148, 521, 4116, 8722, 5659, 4109, 24644, 2088, 7697,
  1029, 24121, 2069, 1030, 1047, 7697, 6165, 3088, 25677, 17446, 5141, 2053, 6160, 2059,
  5644, 15917, 11299, 16930, 3599, 3594, 2567, 6727, 1038, 1551, 2566, 5143, 1031, 2067,
  3095, 8214, 12830, 9751, 3598, 6172, 3613, 6685, 4110, 3080, 3595, 9258, 6158, 520,
  7706, 3096, 1545, 6671, 7697, 6685, 1543, 1033, 1029, 3598, 1559, 3617, 5131, 7701,
  1596, 4109, 2059, 6169, 2568, 6670, 9775, 2572, 5145, 7699, 6670, 1029, 1030, 519,
  7184, 10781, 3595, 5131, 1051, 19505, 517, 3093, 2572, 541, 3094, 4134, 7185, 2080,
  9761, 7723, 4107, 3085, 2572, 9762, 9749, 10783, 1038, 9751, 5133, 15906, 7192, 10268,
  7697, 1032, 9749, 4619, 7193, 4105, 2580, 5652, 1567, 3595, 1558, 6678, 20011, 2054,
  7701, 1540, 1548, 1548, 3595, 9243, 3094, 6169, 1549, 6172, 6671, 8764, 10268, 14399,
  11802, 3087, 8243, 5146, 6166, 16951, 1035, 536, 2066, 1554, 2566, 1029, 3594, 7187,
  6171, 9250, 18989, 4628, 6691, 27704, 3083, 2574, 1549, 5655, 3098, 5663, 2582, 3084,
  4112, 4631, 2566, 16932, 9750, 1542, 4636, 4642, 3596, 1544, 5647, 2060, 1027, 6173,
  4632, 7713, 12321, 3084, 12320, 21042, 10777, 4105, 5146, 2059, 12315, 3601, 9237, 1542,
  1543, 5137, 2061, 550, 2582, 4111, 5651, 4627, 2064, 5646, 8221, 2579, 516, 8251,
  10786, 4631, 2567, 1030, 1030, 2066, 6163, 24122, 6205]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : check 2 rows = true := by decide +kernel

theorem get_row (n i : ℕ) (vs : List ℕ) (h : check n vs = true)
    (lo : n ≤ i) (hi : i < n + vs.length) : ∃ v, checkRow i v = true := by
  induction vs generalizing n with
  | nil => simp at hi; omega
  | cons v vs ih =>
    rw [check, Bool.and_eq_true] at h
    rw [List.length_cons] at hi
    rcases eq_or_lt_of_le lo with rfl | lt
    · exact ⟨v,h.1⟩
    exact ih (n+1) h.2 lt (by omega)

theorem mem_of_good {n k : ℕ} (hn : n ≤ 500) (h : good n k = true) :
    k ∈ (Finset.Ico 1 n).filter
      (fun i => (n^2 - Nat.primeCounting (i*n)).Prime) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh : n*n ≤ 250000 := Nat.mul_le_mul hn hn
  have hkn := h.1.2
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨h.1.1, ?_⟩
  rw [pow_two, rank_spec (k*n) hkn]
  exact (prime_spec _ ((Nat.sub_le _ _).trans hh)).mp h.2

end SunCert
open SunCert

theorem OMA.solution : OMA.R_OeisA238568_conjecture_2_R1_H2_R1.H1 := by
  intro n hn he
  by_cases h : n < 2
  · interval_cases n <;> simp [OeisA238568.a] at he
  have hl : rows.length = 499 := by decide +kernel
  obtain ⟨v, hv⟩ := get_row 2 n rows checked (by omega) (by omega)
  rw [checkRow, Bool.or_eq_true] at hv
  rcases hv with hx|hx
  · simpa [exception] using hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  have hh : 1 < OeisA238568.a n :=
    Finset.one_lt_card.mpr ⟨_, mem_of_good hn hx.1.2, _, mem_of_good hn hx.2, hx.1.1⟩
  omega
