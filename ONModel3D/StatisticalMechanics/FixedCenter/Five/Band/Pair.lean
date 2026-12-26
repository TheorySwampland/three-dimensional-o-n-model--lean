module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Square

/-! The two-copy estimate of `centerstep/repeat.md`, allowing a uniform pressure
error for each copy. Diagonalize the common quadratic majorant once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]

/-- The logarithmic cost of a linear source is bounded by `P` plus a quadratic form. -/
def LinearCost (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ I)
    (S : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (P A : ℝ) : Prop :=
  ∀ v, (∫ x, Real.exp ⟪v, Z x⟫_ℝ ∂μ) ≤ Real.exp (P + A * ⟪v, S v⟫_ℝ)

variable {μ : Measure Ω} {Z : Ω → EuclideanSpace ℝ I}
  {S : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {P A L t : ℝ}

private theorem weighted_cost (hm : LinearCost μ Z S P A)
    (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) (b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (he : ∀ x, ⟪x, S x⟫_ℝ = ∑ i, b i * (U x i) ^ 2)
    (v : I → ℝ) :
    (∫ x, Real.exp (∑ i, v i * (√(b i) * U (Z x) i)) ∂μ) ≤
      Real.exp (P + A * ∑ i, b i ^ 2 * (v i) ^ 2) := by
  let w := WithLp.toLp 2 (fun i => v i * √(b i))
  have hw (x : Ω) : ⟪U.symm w, Z x⟫_ℝ = ∑ i, v i * (√(b i) * U (Z x) i) := by
    rw [← U.inner_map_map, U.apply_symm_apply, PiLp.inner_apply]
    simp only [w, Real.inner_apply, mul_assoc]
  have h := hm (U.symm w)
  simp only [hw, he, U.apply_symm_apply] at h
  refine h.trans_eq ?_
  congr 3
  exact Finset.sum_congr rfl fun i _ => by
    change b i * (v i * √(b i)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (hb i)]
    ring

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasure μ]

theorem quadratic_cost (hZ : Continuous Z) (hm : LinearCost μ Z S P A) (hA : 0 ≤ A)
    (hS : S.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪v, S v⟫_ℝ)
    (hle : ∀ v, ⟪v, S v⟫_ℝ ≤ L * ‖v‖ ^ 2) (ht : 0 ≤ t)
    (hs : 4 * A * t * L ^ 2 ≤ 1 / 2) :
    (∫ x, Real.exp (t * ⟪Z x, S (Z x)⟫_ℝ) ∂μ) ≤
      Real.exp (P + 4 * A * t * LinearMap.trace ℝ (EuclideanSpace ℝ I) (S ∘ₗ S)) := by
  obtain ⟨U, b, hb, _, he⟩ := Quenched.exists_spectrum hS hpos hle
  let Y (i : I) (x : Ω) := √(b i) * U (Z x) i
  have hc (i : I) : Continuous (Y i) :=
    ((PiLp.continuous_apply 2 (fun _ : I => ℝ) i).comp (U.continuous.comp hZ)).const_mul _
  have hy (x : Ω) : ⟪Z x, S (Z x)⟫_ℝ = ∑ i, (Y i x) ^ 2 := by
    rw [he]
    exact Finset.sum_congr rfl fun i _ => by unfold Y; rw [mul_pow, Real.sq_sqrt (hb i).1]
  have hn (i : I) := (hb i).1
  simp only [hy]
  refine (integral_square μ hA ht hc hb (weighted_cost hm U b hn he) hs).trans
    (Real.exp_le_exp.mpr (add_le_add_right ?_ _))
  exact mul_le_mul_of_nonneg_left (diagonal_le_trace hS U b hn he) (by positivity)

/-- Independent copies of the same vector. The error is paid twice and the remaining
cost is proportional to the trace of the squared operator. -/
theorem pair_cost (hZ : Continuous Z) (hm : LinearCost μ Z S P A) (hA : 0 ≤ A)
    (hS : S.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪v, S v⟫_ℝ)
    (hle : ∀ v, ⟪v, S v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (hs : 4 * A ^ 2 * t ^ 2 * L ^ 2 ≤ 1 / 2) :
    (∫ x, ∫ y, Real.exp (t * ⟪Z x, Z y⟫_ℝ) ∂μ ∂μ) ≤
      Real.exp (2 * P + 4 * A ^ 2 * t ^ 2 * LinearMap.trace ℝ (EuclideanSpace ℝ I) (S ∘ₗ S)) := by
  have hq := quadratic_cost hZ hm hA hS hpos hle (show 0 ≤ A * t ^ 2 by positivity)
    (by convert hs using 1; ring)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hq (Real.exp_pos P).le).trans_eq ?_)
  · rw [← integral_const_mul]
    have hc : Continuous fun x => Real.exp (A * t ^ 2 * ⟪Z x, S (Z x)⟫_ℝ) :=
      ((hZ.inner (hS.continuous.comp hZ)).const_mul _).rexp
    refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
      ((hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) (.of_forall fun x => ?_)
    have h := hm (t • Z x)
    simp only [real_inner_smul_left, map_smul, real_inner_smul_right] at h
    refine h.trans_eq ?_
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  · rw [← Real.exp_add]
    congr 1
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
