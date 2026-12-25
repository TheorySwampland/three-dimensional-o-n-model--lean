module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Result

/-! The errors of the layers of the merging add up to at most one, the last step of theorem A of
research/phase-diagram/work/deficit-merge.md. The error of a layer has a negative power of the
ratio of the scale and the layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

/-- The conditions which make the errors small: a large ratio of the layers and a high order. -/
structure Param.Small (P : Param) : Prop where
  ρ : P.ρ ≤ 2
  ratio : 12 * P.d * (2 * P.d + 1) ≤ P.M * P.ε
  order : 4 * P.d * P.ε + 2 * (2 * P.d + 1) ≤ P.ε * P.K
  small : 2 * P.d * (2 * ((1 + P.Λ) * (4 * (2 * P.d : ℕ)) ^ (2 * P.d))) * (P.M:ℝ) ^ (2 * P.d) *
    (Real.exp (1 - P.M / (12 * P.d)) +
      √(1 + P.Λ) * √(4 * Source.gain / P.M ^ 10) ^ P.K * (P.M:ℝ) ^ (2 * P.d)) ≤ 1/2

variable {P : Param}

theorem exp_layer (hP : P.Fits) (hS : P.Small) {y : ℝ} (hy : 1 ≤ y) :
    Real.exp (-(⌊P.M * y ^ P.ε / (6 * P.d)⌋₊ - 1 : ℕ) / 2) ≤
      Real.exp (1 - P.M / (12 * P.d)) * (y ^ (2 * P.d + 1))⁻¹ := by
  have hd : (0:ℝ) < P.d := by exact_mod_cast hP.d
  have hy0 := one_pos.trans_le hy
  have hM := hP.M_pos
  have h1 : 1 + P.ε * Real.log y ≤ y ^ P.ε := by
    rw [Real.rpow_def_of_pos hy0, mul_comm P.ε]
    linarith [Real.add_one_le_exp (Real.log y * P.ε)]
  have h2 : P.M * y ^ P.ε / (6 * P.d) - 2 ≤ ((⌊P.M * y ^ P.ε / (6 * P.d)⌋₊ - 1 : ℕ) : ℝ) := by
    have h3 := Nat.lt_floor_add_one (P.M * y ^ P.ε / (6 * P.d))
    have h4 : (⌊P.M * y ^ P.ε / (6 * P.d)⌋₊ : ℝ) ≤ ((⌊P.M * y ^ P.ε / (6 * P.d)⌋₊ - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : ⌊P.M * y ^ P.ε / (6 * P.d)⌋₊ ≤ ⌊P.M * y ^ P.ε / (6 * P.d)⌋₊ - 1 + 1)
    linarith
  have h5 : (2 * P.d + 1) * Real.log y ≤ P.M * P.ε / (12 * P.d) * Real.log y := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hy)
    rw [le_div_iff₀ (by positivity)]
    linarith [hS.ratio]
  have h6 : P.M / (12 * P.d) + P.M * P.ε / (12 * P.d) * Real.log y ≤
      P.M * y ^ P.ε / (6 * P.d) / 2 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ P.M / (12 * (P.d:ℝ)))
    calc _ = P.M / (12 * P.d) * (1 + P.ε * Real.log y) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have e : (y ^ (2 * P.d + 1))⁻¹ = Real.exp (-((2 * P.d + 1) * Real.log y)) := by
    rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hy0]
    push_cast; ring_nf
  rw [e, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem gain_layer (hP : P.Fits) (hS : P.Small) {y : ℝ} (hy : 1 ≤ y) :
    √((1 + P.Λ) * (4 * Source.gain / (P.M ^ 10 * y ^ P.ε)) ^ P.K) * (P.M * y ^ P.ε) ^ (2 * P.d) ≤
      √(1 + P.Λ) * √(4 * Source.gain / P.M ^ 10) ^ P.K * (P.M:ℝ) ^ (2 * P.d) *
        (y ^ (2 * P.d + 1))⁻¹ := by
  have hy0 := one_pos.trans_le hy
  have hM := hP.M_pos
  have hΛ := hP.one
  have hG : 0 < Source.gain := by norm_num [Source.gain]
  have e1 : √((1 + P.Λ) * (4 * Source.gain / (P.M ^ 10 * y ^ P.ε)) ^ P.K) =
      √(1 + P.Λ) * √(4 * Source.gain / P.M ^ 10) ^ P.K * y ^ (-(P.ε * P.K / 2)) := by
    have h1 : 4 * Source.gain / (P.M ^ 10 * y ^ P.ε) =
        4 * Source.gain / P.M ^ 10 * (y ^ (-(P.ε / 2))) ^ 2 := by
      have h3 : (y ^ (-(P.ε / 2))) ^ 2 = (y ^ P.ε)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_neg hy0.le]
        congr 1; push_cast; ring
      rw [h3, ← div_eq_mul_inv, div_div]
    have h2 : (4 * Source.gain / P.M ^ 10 * (y ^ (-(P.ε / 2))) ^ 2) ^ P.K =
        (√(4 * Source.gain / P.M ^ 10) ^ P.K * y ^ (-(P.ε * P.K / 2))) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm P.K 2, pow_mul (√_),
        Real.sq_sqrt (by positivity), ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy0.le,
        ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy0.le]
      congr 2; push_cast; ring
    rw [h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
  have e2 : y ^ (-(P.ε * P.K / 2)) * (y ^ P.ε) ^ (2 * P.d) ≤ (y ^ (2 * P.d + 1))⁻¹ := by
    rw [← Real.rpow_natCast (y ^ P.ε), ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0,
      ← Real.rpow_natCast y, ← Real.rpow_neg hy0.le]
    refine Real.rpow_le_rpow_of_exponent_le hy ?_
    push_cast
    linarith [hS.order]
  rw [e1, mul_pow]
  calc _ = √(1 + P.Λ) * √(4 * Source.gain / P.M ^ 10) ^ P.K * (P.M:ℝ) ^ (2 * P.d) *
        (y ^ (-(P.ε * P.K / 2)) * (y ^ P.ε) ^ (2 * P.d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)

/-- The error of one layer with the power of the scale. -/
theorem fault_le (hP : P.Fits) (hS : P.Small) (hJ : (P.M:ℝ) ^ P.J ≤ P.L) {m t : ℕ} (hm : m ≤ P.d)
    (ht : t < P.J) : 2 * P.d * (fault P (t+1) * (P.L / P.M ^ t) ^ (P.ρ * m)) ≤
      1/2 * (1/2) ^ (P.J - 1 - t) := by
  have hd : (0:ℝ) < P.d := by exact_mod_cast hP.d
  have hM := hP.M_pos
  have hL := hP.L
  have hΛ := hP.one
  have hM2 : (2:ℝ) ≤ P.M := by exact_mod_cast (by have := hP.three; omega : 2 ≤ P.M)
  set y := P.L / P.M ^ (t+1) with hyd
  have hy2 : (2:ℝ) ^ (P.J - 1 - t) ≤ y := by
    rw [hyd, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hJ
    calc (2:ℝ) ^ (P.J - 1 - t) * P.M ^ (t+1) ≤ P.M ^ (P.J - 1 - t) * P.M ^ (t+1) := by gcongr
      _ = P.M ^ P.J := by rw [← pow_add]; congr 1; omega
  have hy : 1 ≤ y := (one_le_pow₀ one_le_two).trans hy2
  have hy0 := one_pos.trans_le hy
  have hr : P.ratio (t+1) = y := max_eq_right hy
  have e1 : P.L / P.M ^ t = P.M * y := by rw [hyd, pow_succ]; field_simp
  have h1 : (P.L / P.M ^ t) ^ (P.ρ * m) ≤ (P.M * y) ^ (2 * P.d) := by
    rw [e1, ← Real.rpow_natCast (P.M * y)]
    refine Real.rpow_le_rpow_of_exponent_le (by nlinarith) ?_
    push_cast
    exact mul_le_mul hS.ρ (by exact_mod_cast hm) (Nat.cast_nonneg _) two_pos.le
  have h2 : fault P (t+1) ≤ 2 * ((1 + P.Λ) * (4 * (2 * P.d : ℕ)) ^ (2 * P.d)) *
      ((Real.exp (1 - P.M / (12 * P.d)) + √(1 + P.Λ) * √(4 * Source.gain / P.M ^ 10) ^ P.K *
        (P.M:ℝ) ^ (2 * P.d)) * (y ^ (2 * P.d + 1))⁻¹) := by
    have a := add_le_add (exp_layer hP hS hy) (gain_layer hP hS hy)
    rw [← add_mul] at a
    unfold fault Param.gain Param.cut
    rw [hr, mul_assoc 2 _ (_ * (y ^ (2 * P.d + 1))⁻¹)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by positivity)) two_pos.le
  have h3 : 0 ≤ (P.L / P.M ^ t) ^ (P.ρ * m) := by positivity
  have h4 : 0 ≤ Real.exp (1 - P.M / (12 * P.d)) + √(1 + P.Λ) * √(4 * Source.gain / P.M ^ 10) ^ P.K *
      (P.M:ℝ) ^ (2 * P.d) := by positivity
  calc _ ≤ 2 * P.d * (2 * ((1 + P.Λ) * (4 * (2 * P.d : ℕ)) ^ (2 * P.d)) *
        ((Real.exp (1 - P.M / (12 * P.d)) + √(1 + P.Λ) * √(4 * Source.gain / P.M ^ 10) ^ P.K *
          (P.M:ℝ) ^ (2 * P.d)) * (y ^ (2 * P.d + 1))⁻¹) * (P.M * y) ^ (2 * P.d)) := by
        gcongr
    _ = (2 * P.d * (2 * ((1 + P.Λ) * (4 * (2 * P.d : ℕ)) ^ (2 * P.d))) * (P.M:ℝ) ^ (2 * P.d) *
        (Real.exp (1 - P.M / (12 * P.d)) + √(1 + P.Λ) * √(4 * Source.gain / P.M ^ 10) ^ P.K *
          (P.M:ℝ) ^ (2 * P.d))) * y⁻¹ := by
        have e2 : (y ^ (2 * P.d + 1))⁻¹ * (P.M * y) ^ (2 * P.d) = (P.M:ℝ) ^ (2 * P.d) * y⁻¹ := by
          rw [mul_pow, pow_succ]; field_simp
        rw [mul_assoc (2 * _), mul_assoc _ (y ^ (2 * P.d + 1))⁻¹, e2]; ring
    _ ≤ 1/2 * (1/2) ^ (P.J - 1 - t) := by
        refine mul_le_mul hS.small ?_ (by positivity) (by norm_num)
        rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) hy2

/-- The errors of all layers. -/
theorem fault_sum (hP : P.Fits) (hS : P.Small) (hJ : (P.M:ℝ) ^ P.J ≤ P.L) {m : ℕ} (hm : m ≤ P.d) :
    ∑ t ∈ Ico 0 P.J, 2 * P.d * (fault P (t+1) * (P.L / P.M ^ t) ^ (P.ρ * m)) ≤ 1 := by
  rw [← range_eq_Ico]
  refine (sum_le_sum fun t ht => fault_le hP hS hJ hm (mem_range.1 ht)).trans ?_
  rw [sum_range_reflect (fun k => (1/2 : ℝ) * (1/2) ^ k), ← mul_sum]
  have h : ∑ k ∈ range P.J, (1/2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0:ℝ) < (1/2) ^ P.J := by positivity
    linarith
  linarith

variable {N : ℕ+} {ι : Type} [Fintype ι] [DecidableEq ι] {i j : Fin N}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Theorem A for the amplitudes, with the errors absorbed. -/
theorem cumulant_bound (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hP : P.Fits) (hS : P.Small) {β C : ℝ} (I : Input β i j ν C P)
    (h0 : ∀ x, link ν.toMeasure (amp i j x) (amp i j x) ≤ C * P.size 0 ^ 2)
    (hJ : (P.M:ℝ) ^ P.J ≤ P.L) (x : ι → Site) {E : Set Site} {Z : SpinConfiguration N → ℝ}
    (hZ : Tame Z) (hZ2 : ∫ σ, Z σ ^ 2 ∂ν.toMeasure ≤ 1) (hZE : Measurable[sites E] Z)
    {D : Finset (Finset (Option ι))} (hD : Family D) (hc : ∀ k, ∃ B ∈ D, some k ∈ B)
    (hl : ∑ B ∈ D, #B ≤ P.d) {Z₀ : ℝ} (hW : ∀ t s, Reach (frame P x E) 0 P.J (initial D) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀) :
    |∏ B ∈ D, cum ν.toMeasure (fun k => k.elim Z fun k => amp i j (x k)) B| ≤
      2 * branch (initial D) * (((P.d:ℝ) ^ 2 * (2 * P.d : ℕ)) ^ P.d *
        (16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι * Z₀ *
          (P.L / P.M ^ P.J) ^ (P.ρ * Fintype.card ι)) := by
  have hm : Fintype.card ι ≤ P.d := by
    refine le_trans ?_ hl
    have h1 : univ.map .some ⊆ D.biUnion id := fun q hq => by
      obtain ⟨k, -, rfl⟩ := mem_map.1 hq
      obtain ⟨B, hB, hk⟩ := hc k
      exact mem_biUnion.2 ⟨B, hB, hk⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    rwa [card_map, card_univ] at h2
  have h := cumulant_merge hr hs hP I h0 hJ x hZ hZ2 hZE hD hc hl hW
  have hM := hP.M_pos
  have h1 : 1 ≤ (P.L / P.M ^ P.J) ^ (P.ρ * Fintype.card ι) :=
    Real.one_le_rpow ((one_le_div (by positivity)).2 hJ) (mul_nonneg hP.ρ (Nat.cast_nonneg _))
  have h2 := fault_sum hP hS hJ hm
  have hZ₀ : 0 ≤ Z₀ := le_trans (by have := hP.L; unfold cost; positivity) (hW 0 _ .start)
  have hΛ := hP.one
  have hβ := hP.β
  refine h.trans ?_
  calc _ ≤ (branch (initial D) : ℝ) * (((P.d:ℝ) ^ 2 * (2 * P.d : ℕ)) ^ P.d *
        (16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι * Z₀ *
          (2 * (P.L / P.M ^ P.J) ^ (P.ρ * Fintype.card ι))) := by
        gcongr
        linarith
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end
