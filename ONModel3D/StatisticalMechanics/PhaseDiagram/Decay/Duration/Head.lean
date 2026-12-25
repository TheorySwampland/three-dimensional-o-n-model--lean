module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Slot

/-! The first table after the extraction, summable/duration.md (4). A table of `k`
labels at the origin against `h` inner sites and `k - h` outer windows is bounded by
the rates of single ends, by the interlacing at a multiple point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : Window} {k h : ℕ} {r C : ℝ} {Y : Multiset Site}

theorem unit_nonneg (x : Site) : (0 : Window) ≤ unit x := Finsupp.single_nonneg.mpr zero_le_one

theorem row_zero (W U : Window) (k : ℕ) :
    row i j ν W U k 0 = k.factorial * arm i j ν W k := by
  rw [arm, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  simp [row]

theorem arm_le_one (hb : RowBound i j ν) (hW : 0 ≤ W) (h1 : two i j ν (unit 0) W = 1) (k : ℕ) :
    arm i j ν W k ≤ 1 := by
  rw [arm, div_le_one (by exact_mod_cast k.factorial_pos)]
  have h := hb (unit 0) (Multiset.replicate k W) (unit_nonneg 0)
    fun w hw => (Multiset.eq_of_mem_replicate hw) ▸ hW
  simpa [row, h1] using h

theorem row_one :
    row i j ν W (r • (Y.map unit).sum) k 1 =
      (Y.map fun y => r * row i j ν W (unit y) k 1).sum := by
  simp only [row, Multiset.replicate_one, Multiset.singleton_add]
  exact slot_sum _ _ _ _

/-- The lower row at one end, `C_k / A_(k-1)` in the notes. -/
theorem lower_row (hb : RowBound i j ν) (hW : 0 ≤ W)
    (h1 : two i j ν (unit 0) W = 1) (hk : 2 ≤ k) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hY : ∀ y ∈ Y, r * two i j ν (unit 0) (unit y) ≤ C) (hc : Y.card ≤ k)
    (hA : 0 < arm i j ν W (k - 1)) :
    row i j ν W (r • (Y.map unit).sum) (k - 1) 1 /
      row i j ν W (r • (Y.map unit).sum) (k - 1) 0 ≤ k * C / arm i j ν W (k - 1) := by
  have hf : (0 : ℝ) < (k - 1).factorial := by exact_mod_cast (k - 1).factorial_pos
  rw [row_zero, row_one, div_le_div_iff₀ (mul_pos hf hA) hA]
  have hs : (Y.map fun y => r * row i j ν W (unit y) (k - 1) 1).sum ≤
      Y.card • ((k - 1).factorial * C) := by
    refine (Multiset.sum_le_card_nsmul _ _ fun x hx => ?_).trans_eq (by rw [Multiset.card_map])
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have h := hb (unit 0) (Multiset.replicate 1 (unit y) + Multiset.replicate (k - 1 - 1) W)
      (unit_nonneg 0) fun w hw => by
        rcases Multiset.mem_add.mp hw with hw | hw
        · exact (Multiset.eq_of_mem_replicate hw) ▸ unit_nonneg y
        · exact (Multiset.eq_of_mem_replicate hw) ▸ hW
    have hcard : (Multiset.replicate 1 (unit y) + Multiset.replicate (k - 1 - 1) W).card = k - 1 := by
      simp only [Multiset.card_add, Multiset.card_replicate]
      omega
    rw [hcard] at h
    have h' : row i j ν W (unit y) (k - 1) 1 ≤
        (k - 1).factorial * two i j ν (unit 0) (unit y) := by
      refine h.trans_eq ?_
      simp [h1]
    calc
      _ ≤ r * ((k - 1).factorial * two i j ν (unit 0) (unit y)) :=
        mul_le_mul_of_nonneg_left h' hr
      _ = (k - 1).factorial * (r * two i j ν (unit 0) (unit y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hY y hy) hf.le
  have hk' : Y.card • ((k - 1).factorial * C : ℝ) ≤ (k - 1).factorial * (k * C) := by
    rw [nsmul_eq_mul]
    have : (Y.card : ℝ) ≤ k := by exact_mod_cast hc
    nlinarith [mul_nonneg hf.le hC]
  calc
    _ ≤ (k - 1).factorial * (k * C) * arm i j ν W (k - 1) :=
      mul_le_mul_of_nonneg_right (hs.trans hk') hA.le
    _ = _ := by ring

theorem head_le (hpos : Positive i j ν) (hx : RootInterlacing i j ν) (hb : RowBound i j ν)
    (hW : 0 ≤ W) (h1 : two i j ν (unit 0) W = 1) (hk : 2 ≤ k) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hY : ∀ y ∈ Y, r * two i j ν (unit 0) (unit y) ≤ C) (hc : Y.card ≤ k)
    (hA : 0 < arm i j ν W k) (hB : 0 < arm i j ν W (k - 1)) :
    r ^ Y.card * windowed i j ν (Multiset.replicate k (unit 0))
        (Y.map unit + Multiset.replicate (k - Y.card) W) ≤
      k.factorial * arm i j ν W k * (k * (k * k * C + 1) ^ (k - 1) *
        (arm i j ν W (k - 1))⁻¹ ^ (k - 1) * (1 + (Y.map fun y => r * visit i j ν W k y).sum)) := by
  set A := arm i j ν W k
  set B := arm i j ν W (k - 1)
  set E := k * k * C + 1
  set U := r • (Y.map unit).sum
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast one_le_two.trans hk
  have hE : 1 ≤ E := by simp only [E, le_add_iff_nonneg_left]; positivity
  have hB1 : B ≤ 1 := arm_le_one hb hW h1 _
  have hBi : 1 ≤ B⁻¹ := (one_le_inv₀ hB).mpr hB1
  have hfA : 0 < k.factorial * A := mul_pos (by exact_mod_cast k.factorial_pos) hA
  have hP : ∀ v ∈ Multiset.replicate k (unit 0), (0 : Window) ≤ v :=
    fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg 0
  have hWs (m : ℕ) : ∀ v ∈ Multiset.replicate m W, 0 ≤ v :=
    fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ hW
  have hvis (y : Site) : 0 ≤ visit i j ν W k y := by
    refine div_nonneg (hpos _ _ hP fun v hv => ?_) hfA.le
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg y
    · exact hWs _ v hv
  have hsum : 0 ≤ (Y.map fun y => r * visit i j ν W k y).sum :=
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
      exact mul_nonneg hr (hvis y)
  have hD : 1 ≤ k * E ^ (k - 1) * B⁻¹ ^ (k - 1) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ hE)) (one_le_pow₀ hBi)
  rcases Nat.eq_zero_or_pos Y.card with h0 | hh
  · rw [Multiset.card_eq_zero.mp h0]
    have he := row_zero (i := i) (j := j) (ν := ν) W 0 k
    simp only [row, Multiset.replicate_zero, Nat.sub_zero] at he
    simp only [Multiset.card_zero, pow_zero, one_mul, Multiset.map_zero, Nat.sub_zero,
      Multiset.sum_zero, add_zero, mul_one, he]
    exact le_mul_of_one_le_right hfA.le hD
  have hsU (y : Site) (hy : y ∈ Y) : r • unit y ≤ U :=
    smul_le_smul_of_nonneg_left (Multiset.single_le_sum
      (fun v hv => by obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hv; exact unit_nonneg z) _
      (Multiset.mem_map_of_mem _ hy)) hr
  have hU : 0 ≤ U := smul_nonneg hr (Multiset.sum_nonneg fun v hv => by
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hv; exact unit_nonneg z)
  have hle : r ^ Y.card * windowed i j ν (Multiset.replicate k (unit 0))
      (Y.map unit + Multiset.replicate (k - Y.card) W) ≤ row i j ν W U k Y.card := by
    have h := replace_le hpos hP hU ((Y.map unit).map (r • ·)) (fun v hv => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hv
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hw
      exact ⟨smul_nonneg hr (unit_nonneg y), hsU y hy⟩) _ (hWs (k - Y.card))
    rwa [windowed_smul, Multiset.card_map, Multiset.card_map, Multiset.card_map] at h
  refine hle.trans ?_
  have hR0 : row i j ν W U k 0 = k.factorial * A := row_zero _ _ _
  have hi := hx W U k Y.card hW hU hk hh hc hA hB
  rw [hR0] at hi
  have hv : row i j ν W U k 1 / (k.factorial * A) = (Y.map fun y => r * visit i j ν W k y).sum := by
    rw [row_one, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
    simp only [visit, mul_assoc, div_eq_mul_inv, A]
  rw [hv] at hi
  have hlow := lower_row hb hW h1 hk hr hC hY hc hB
  have hq : 0 ≤ row i j ν W U (k - 1) 1 / row i j ν W U (k - 1) 0 := by
    rw [row_zero, row_one]
    refine div_nonneg (Multiset.sum_nonneg fun x hx => ?_)
      (mul_pos (by exact_mod_cast (k - 1).factorial_pos) hB).le
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    refine mul_nonneg hr (hpos _ _ (fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg 0)
      fun v hv => ?_)
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg y
    · exact hWs _ v hv
  have hbase : ((k - 1 : ℕ) : ℝ) * (row i j ν W U (k - 1) 1 / row i j ν W U (k - 1) 0) ≤
      E * B⁻¹ := by
    have hk2 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    calc
      _ ≤ (k : ℝ) * (k * C / B) := mul_le_mul hk2 hlow hq (by positivity)
      _ = k * k * C * B⁻¹ := by ring
      _ ≤ E * B⁻¹ := mul_le_mul_of_nonneg_right (by simp [E]) (by positivity)
  have hpow : (((k - 1 : ℕ) : ℝ) *
      (row i j ν W U (k - 1) 1 / row i j ν W U (k - 1) 0)) ^ (Y.card - 1) ≤
      E ^ (k - 1) * B⁻¹ ^ (k - 1) := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hq) hbase _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hE hBi) (by omega))
  set v := (Y.map fun y => r * visit i j ν W k y).sum
  have hrow : 0 ≤ row i j ν W U k Y.card / (k.factorial * A) := by
    refine div_nonneg (hpos _ _ hP fun v hv => ?_) hfA.le
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ hU
    · exact hWs _ v hv
  have hch : (1 : ℝ) ≤ k.choose Y.card := by exact_mod_cast Nat.choose_pos hc
  have hfac : (1 : ℝ) ≤ (Y.card - 1).factorial := by exact_mod_cast (Y.card - 1).factorial_pos
  have hfin : row i j ν W U k Y.card / (k.factorial * A) ≤
      k * E ^ (k - 1) * B⁻¹ ^ (k - 1) * (1 + v) := by
    calc
      _ ≤ k.choose Y.card * (row i j ν W U k Y.card / (k.factorial * A)) :=
        le_mul_of_one_le_left hrow hch
      _ ≤ _ := hi
      _ ≤ k * v * (E ^ (k - 1) * B⁻¹ ^ (k - 1)) :=
        (div_le_self (mul_nonneg (by positivity)
          (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hq) _)) hfac).trans
          (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = k * E ^ (k - 1) * B⁻¹ ^ (k - 1) * v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact (div_le_iff₀' hfA).mp hfin

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
