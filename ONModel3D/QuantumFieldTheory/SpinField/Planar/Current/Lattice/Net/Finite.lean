module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Kernel
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# One finite net for all functions of the inner variable

Read a bounded function on the finitely many directions that carry the
large images. Functions with nearly the same readings have nearly the
same images. A finite cover of the cube of readings gives a net whose
size does not depend on the spaces.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open MeasureTheory Filter Metric
open scoped RealInnerProductSpace ENNReal

variable {W A : Type} [MeasurableSpace W] [MeasurableSpace A] {μ : Measure W} {ρ : Measure A}
  {ψ : W × A → ℝ} {C : ℝ}

/-- Measurable functions with values in [−1, 1]. -/
structure IsUnit (f : A → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ a, |f a| ≤ 1

theorem IsUnit.memLp [IsProbabilityMeasure ρ] {f : A → ℝ} (h : IsUnit f) : MemLp f 2 ρ :=
  MemLp.of_bound h.measurable.aestronglyMeasurable 1 (.of_forall fun a => h.bound a)

theorem isUnit_zero : IsUnit (fun _ : A => (0 : ℝ)) := ⟨measurable_const, fun _ => by simp⟩

/-- The class of a bounded function. -/
def vector (ρ : Measure A) [IsProbabilityMeasure ρ] {f : A → ℝ} (h : IsUnit f) : Lp ℝ 2 ρ :=
  h.memLp.toLp f

theorem vector_norm [IsProbabilityMeasure ρ] {f : A → ℝ} (h : IsUnit f) :
    ‖vector ρ h‖ ≤ 1 := by
  have hs : ‖vector ρ h‖ ^ 2 ≤ 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hi : ∫ a, ⟪(vector ρ h) a, (vector ρ h) a⟫ ∂ρ = ∫ a, f a ^ 2 ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [h.memLp.coeFn_toLp (μ := ρ)] with a ha
      change (vector ρ h) a * (vector ρ h) a = _
      rw [vector, ha, sq]
    rw [hi]
    refine (integral_mono_of_nonneg (.of_forall fun a => sq_nonneg _)
      (integrable_const (1 ^ 2 : ℝ)) (.of_forall fun a => sq_le_sq' ?_ ?_)).trans_eq ?_
    · exact (abs_le.mp (h.bound a)).1
    · exact (abs_le.mp (h.bound a)).2
    · rw [integral_const, probReal_univ, one_smul]
  exact le_of_sq_le_sq hs zero_le_one

omit [MeasurableSpace W] in
theorem image_vector_sub [IsProbabilityMeasure ρ] {f g : A → ℝ}
    (hf : IsUnit f) (hg : IsUnit g) (w : W) :
    image ψ ρ (vector ρ hf - vector ρ hg) w = ∫ a, ψ (w, a) * (f a - g a) ∂ρ := by
  refine integral_congr_ae ?_
  filter_upwards [hf.memLp.coeFn_toLp (μ := ρ), hg.memLp.coeFn_toLp (μ := ρ),
    Lp.coeFn_sub (vector ρ hf) (vector ρ hg)] with a h₁ h₂ h₃
  rw [h₃, Pi.sub_apply, vector, vector, h₁, h₂]

/-- The part of a vector outside the span of an orthonormal family. -/
private theorem remainder [IsProbabilityMeasure ρ] {n : ℕ} {v : Fin n → Lp ℝ 2 ρ}
    (hv : Orthonormal ℝ v) (x : Lp ℝ 2 ρ) :
    (∀ k, ⟪v k, x - ∑ i, ⟪v i, x⟫ • v i⟫ = 0) ∧ ‖x - ∑ i, ⟪v i, x⟫ • v i‖ ≤ ‖x‖ := by
  have ho (k : Fin n) : ⟪v k, x - ∑ i, ⟪v i, x⟫ • v i⟫ = 0 := by
    rw [inner_sub_right, hv.inner_right_fintype, sub_self]
  refine ⟨ho, ?_⟩
  let y := x - ∑ i, ⟪v i, x⟫ • v i
  have hy : ⟪y, ∑ i, ⟪v i, x⟫ • v i⟫ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_right, show ⟪y, v i⟫ = 0 from (real_inner_comm _ _).trans (ho i), mul_zero]
  have hx : x = y + ∑ i, ⟪v i, x⟫ • v i := (sub_add_cancel _ _).symm
  have hs := norm_add_sq_real y (∑ i, ⟪v i, x⟫ • v i)
  rw [hy, ← hx] at hs
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  change ‖y‖ ^ 2 ≤ _
  rw [hs]
  nlinarith [sq_nonneg ‖∑ i, ⟪v i, x⟫ • v i‖]

private theorem close [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (hψ : IsKernel ψ C)
    {n : ℕ} {v : Fin n → Lp ℝ 2 ρ} (hv : Orthonormal ℝ v) {ε η : ℝ} (hε : 0 < ε)
    (hd : ∀ x : Lp ℝ 2 ρ, (∀ k, ⟪v k, x⟫ = 0) → energy ψ μ ρ x ≤ ε * ‖x‖ ^ 2)
    {x y : Lp ℝ 2 ρ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hη : ∀ k, |⟪v k, x⟫ - ⟪v k, y⟫| ≤ η) :
    energy ψ μ ρ (x - y) ≤ 2 * C ^ 2 * (n * η ^ 2) + 8 * ε := by
  let c (k : Fin n) := ⟪v k, x - y⟫
  let s := ∑ k, c k • v k
  obtain ⟨h₁, h₂⟩ := remainder hv (x - y)
  have hr := hd _ h₁
  have hn : ‖x - y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have h₃ : energy ψ μ ρ (x - y - s) ≤ ε * 4 := by
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    exact (pow_le_pow_left₀ (norm_nonneg _) (h₂.trans hn) 2).trans_eq (by norm_num)
  have h₄ : ‖s‖ ^ 2 ≤ n * η ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] :
        ∑ _k : Fin n, η ^ 2 = n * η ^ 2)
    change c k * c k ≤ η ^ 2
    have hk := hη k
    rw [← inner_sub_right] at hk
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  have h₅ := energy_le (μ := μ) hψ s
  have h₆ := energy_add (μ := μ) hψ s (x - y - s)
  rw [add_sub_cancel] at h₆
  have h₇ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg C)
  linarith

/-- A net for the images of all functions bounded by one. -/
theorem kernel_net (C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ {W A : Type} [MeasurableSpace W] [MeasurableSpace A] (μ : Measure W)
      (ρ : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (ψ : W × A → ℝ),
      IsKernel ψ C → ∃ X : Fin N → A → ℝ, (∀ j, IsUnit (X j)) ∧
        ∀ f : A → ℝ, IsUnit f → ∃ j, ∫ w, (∫ a, ψ (w, a) * (f a - X j a) ∂ρ) ^ 2 ∂μ ≤ κ := by
  classical
  let ε := κ / 16
  have hε : 0 < ε := by positivity
  let m := ⌊C ^ 2 / ε⌋₊
  let η := Real.sqrt (κ / (16 * (C ^ 2 + 1) * (m + 1)))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨t, -, ht, hcover⟩ := (isCompact_closedBall (0 : Fin m → ℝ) 1).finite_cover_balls hη
  let e := ht.toFinset.equivFin
  refine ⟨ht.toFinset.card, fun {W A} _ _ μ ρ _ _ ψ hψ => ?_⟩
  obtain ⟨n, hn, v, hv, hd⟩ := exists_directions (μ := μ) (ρ := ρ) hψ hε
  let code (f : A → ℝ) (hf : IsUnit f) : Fin m → ℝ := fun k =>
    if hk : k.val < n then ⟪v ⟨k.val, hk⟩, vector ρ hf⟫ else 0
  have hcode (f : A → ℝ) (hf : IsUnit f) : code f hf ∈ closedBall (0 : Fin m → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    simp only [code]
    split
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [hv.1, one_mul]
      exact vector_norm hf
    · simp
  let near (y : Fin m → ℝ) (f : A → ℝ) : Prop := ∃ hf : IsUnit f, code f hf ∈ ball y η
  let X (j : Fin ht.toFinset.card) : A → ℝ :=
    if h : ∃ f, near (e.symm j).val f then h.choose else fun _ => 0
  have hX (j : Fin ht.toFinset.card) : IsUnit (X j) := by
    simp only [X]
    split
    · next h => exact h.choose_spec.choose
    · exact isUnit_zero
  refine ⟨X, hX, fun f hf => ?_⟩
  obtain ⟨y, hy, hfy⟩ := Set.mem_iUnion₂.mp (hcover (hcode f hf))
  let j := e ⟨y, ht.mem_toFinset.mpr hy⟩
  have hj : (e.symm j).val = y := by simp only [j, Equiv.symm_apply_apply]
  have hex : ∃ g, near (e.symm j).val g := ⟨f, hf, hj ▸ hfy⟩
  have hXj : X j = hex.choose := dite_eq_left hex
  obtain ⟨hg, hgy⟩ : near y (X j) := by
    rw [hXj, ← hj]
    exact hex.choose_spec
  refine ⟨j, ?_⟩
  have hdiff (k : Fin n) : |⟪v k, vector ρ hf⟫ - ⟪v k, vector ρ hg⟫| ≤ 2 * η := by
    have hk : k.val < m := k.isLt.trans_le hn
    have h₁ := (dist_le_pi_dist (code f hf) y ⟨k.val, hk⟩).trans_lt (mem_ball.mp hfy)
    have h₂ := (dist_le_pi_dist (code (X j) hg) y ⟨k.val, hk⟩).trans_lt (mem_ball.mp hgy)
    have h₃ := dist_triangle_right (code f hf ⟨k.val, hk⟩) (code (X j) hg ⟨k.val, hk⟩) (y ⟨k.val, hk⟩)
    simp only [code, k.isLt, dite_true, Fin.eta] at h₁ h₂ h₃
    rw [Real.dist_eq] at h₃
    linarith
  have hc := close (μ := μ) hψ hv hε hd (vector_norm hf) (vector_norm hg) hdiff
  have he : energy ψ μ ρ (vector ρ hf - vector ρ hg) =
      ∫ w, (∫ a, ψ (w, a) * (f a - X j a) ∂ρ) ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun w => by
      dsimp only
      rw [image_vector_sub hf hg])
  rw [← he]
  refine hc.trans ?_
  have hs : η ^ 2 = κ / (16 * (C ^ 2 + 1) * (m + 1)) := Real.sq_sqrt (by positivity)
  have hm : (n : ℝ) ≤ m := by exact_mod_cast hn
  have h₁ : 2 * C ^ 2 * (n * (2 * η) ^ 2) ≤ κ / 2 := by
    have h₂ : 2 * C ^ 2 * (n * (2 * η) ^ 2) ≤ 8 * (C ^ 2 + 1) * (m + 1) * η ^ 2 := by
      have h₃ : C ^ 2 * n ≤ (C ^ 2 + 1) * (m + 1) :=
        mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg n) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg η)]
    refine h₂.trans_eq ?_
    rw [hs]
    field_simp
    ring
  have h₂ : 8 * ε = κ / 2 := by simp only [ε]; ring
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
