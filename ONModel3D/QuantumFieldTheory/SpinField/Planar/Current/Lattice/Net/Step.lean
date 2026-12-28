module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Merge

/-!
# Replacing the first cube by the points of the net

The error of the replacement is averaged over the double cube. Its mean
square is an integral over the joint law of the first cube and the far
outside, which is bounded by the product law. For frozen parameters the
net controls it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r N : ℕ} {x : Site}
  {F Z : Observable} {X : Fin N → Observable} {δ K : ℝ}

/-- The sites far from the cube at x. -/
def far (x : Site) (r : ℕ) : Set Site := {u | u - x ∉ box (6 * r - 1)}

/-- The double cube and the far outside have a bounded joint density. -/
theorem outer_law (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop, ∀ x : Site,
      ∃ out : ProbabilityMeasure (SpinConfiguration 2),
        jointLaw (box (2 * r)) (far x r) (shift x) ν ≤ ENNReal.ofReal K •
          (seenLaw (far x r) out).prod (seenLaw (box (2 * r)) (freeLaw (box (4 * r)))) := by
  obtain ⟨C, hC, h₁⟩ := inner_gate ht (q := 4) (by norm_num)
  obtain ⟨A, hA, h₂⟩ := outer_gate ht (q := 4) (by norm_num)
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  filter_upwards [eventually_ge_atTop 40] with r hr x
  have hr' : (40 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨out, ho⟩ := outer_bound (c := 6 * r) hν (by omega) (by omega) hA hC
    (h₁ (2 * r) (4 * r) _ (by omega) (by push_cast; linarith))
    (fun m _ => h₂ (4 * r + 1) (6 * r) _ _ (by omega) (by push_cast; linarith)
      fun u hu => (Finset.mem_sdiff.mp hu).2) x
  exact ⟨out, jointLaw_le (continuous_shift x).measurable (mul_pos hC hA) ho⟩

/-- The function with the first cube replaced by its net points. -/
def replaced (x : Site) (r : ℕ) (F : Observable) (X : Fin N → Observable) (δ : ℝ) : Observable :=
  fun σ => ∑ j, X j (shift x σ) * part x r F X δ j σ

/-- The averaged error as a function of the first cube and the parameters. -/
def error (x : Site) (r : ℕ) (F : Observable) (X : Fin N → Observable) (δ : ℝ)
    (z : SpinConfiguration 2 × SpinConfiguration 2) : ℝ :=
  ∑ j, gap x r F (X j) z * part x r F X δ j z.2

theorem error_measurable (hF : Measurable F) (hX : ∀ j, Measurable (X j)) :
    Measurable (error x r F X δ) :=
  Finset.measurable_fun_sum _ fun j _ => (gap_measurable hF (hX j)).mul
    ((part_unit hF hX δ j).measurable.comp measurable_snd)

variable {S : Set Site}

/-- The average over the interior of the double cube is the averaged error. -/
theorem average_error (hF : IsUnit F) (hX : ∀ j, IsCube (X j) r)
    (hd : DependsOn F ({u | u - x ∈ box r} ∪ S)) (hS : ∀ u ∈ S, u - x ∉ box (2 * r - 1))
    (hn : ∀ ω, ∃ j, defect x r F (X j) ω ≤ δ) (σ : SpinConfiguration 2) :
    gibbsAverage (move x (box (2 * r - 1))) (fun τ => F τ - replaced x r F X δ τ) σ =
      error x r F X δ (shift x σ, σ) := by
  obtain ⟨j, hj, hi⟩ := chosen_unique (hn σ)
  let e : Observable := fun τ => slice x r F σ τ - X j τ
  have he : Measurable e := (slice_cube hF σ).unit.measurable.sub (hX j).unit.measurable
  have hm : Measurable fun τ => F τ - replaced x r F X δ τ :=
    hF.measurable.sub (Finset.measurable_fun_sum _ fun i _ =>
      ((hX i).unit.measurable.comp (continuous_shift x).measurable).mul
        (part_unit hF.measurable (fun i => (hX i).unit.measurable) δ i).measurable)
  have hr : error x r F X δ (shift x σ, σ) = veil r e (shift x σ) :=
    part_sum hj hi fun i => gap x r F (X i) (shift x σ, σ)
  have hc := gibbsAverage_finite (X := fun τ => e (shift x τ))
    (he.comp (continuous_shift x).measurable) (move x (box (2 * r - 1))) σ
  rw [hr, veil, shift_average he, gibbsAverage_finite hm, hc]
  congr 1
  funext η
  let τ := fillRegion (move x (box (2 * r - 1))) σ η
  have hS' (u : Site) (hu : u ∈ S) : τ u = σ u := by
    refine dite_eq_right fun hm => ?_
    obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hm
    change x + v = u at hvu
    exact hS u hu (by rwa [← hvu, add_sub_cancel_left])
  have hp (i : Fin N) : part x r F X δ i τ = part x r F X δ i σ := part_dep hd X δ i hS'
  have h₁ : replaced x r F X δ τ = X j (shift x τ) := by
    simp only [replaced, hp]
    exact part_sum hj hi fun i => X i (shift x τ)
  have h₂ : F τ = slice x r F σ (shift x τ) := by
    rw [← slice_congr hd hS']
    exact congrArg F (merge_self x r τ).symm
  change F τ - replaced x r F X δ τ = e (shift x τ)
  rw [h₁, h₂]

/-- The mean square of the averaged error is at most K δ. -/
theorem error_square (hr : 0 < r) (hF : IsUnit F) (hX : ∀ j, IsCube (X j) r)
    (hd : DependsOn F ({u | u - x ∈ box r} ∪ S)) (hS : S ⊆ far x r)
    (hn : ∀ ω, ∃ j, defect x r F (X j) ω ≤ δ) (hK : 0 < K)
    {out : ProbabilityMeasure (SpinConfiguration 2)}
    (hl : jointLaw (box (2 * r)) (far x r) (shift x) ν ≤ ENNReal.ofReal K •
      (seenLaw (far x r) out).prod (seenLaw (box (2 * r)) (freeLaw (box (4 * r))))) :
    ∫ σ, error x r F X δ (shift x σ, σ) ^ 2 ∂ν.toMeasure ≤ K * δ := by
  let E := error x r F X δ
  have hE : Measurable E := error_measurable hF.measurable fun j => (hX j).unit.measurable
  have hwa (w ω : SpinConfiguration 2) : E (reset (box (2 * r)) w, ω) = E (w, ω) := by
    refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
    refine reset_eq ((veil_dep hr ((slice_cube hF ω).unit.measurable.sub (hX j).unit.measurable)
      fun τ τ' h => congrArg₂ (· - ·) ((slice_cube hF ω).dep h) ((hX j).dep h)).mono ?_) w
    exact Finset.coe_subset.mpr Finset.sdiff_subset
  have hwb (w ω : SpinConfiguration 2) : E (w, reset (far x r) ω) = E (w, ω) := by
    have hω (u : Site) (hu : u ∈ S) : reset (far x r) ω u = ω u := by
      simp only [reset, hS hu, ite_true]
    refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) ?_ (part_dep hd X δ j hω)
    simp only [gap, slice_congr hd hω]
  have hone (ω : SpinConfiguration 2) : ∃ j, ω ∈ chosen x r F X δ j ∧
      ∀ w, E (w, ω) = gap x r F (X j) (w, ω) := by
    obtain ⟨j, hj, hi⟩ := chosen_unique (hn ω)
    exact ⟨j, hj, fun w => part_sum hj hi fun i => gap x r F (X i) (w, ω)⟩
  have hb (z : SpinConfiguration 2 × SpinConfiguration 2) : ‖E z ^ 2‖ ≤ 4 := by
    obtain ⟨j, _, h⟩ := hone z.2
    rw [show E z = gap x r F (X j) z from h z.1, norm_pow, Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (gap_bound hF (hX j).unit z) 2).trans_eq (by norm_num)
  let Φ (y : SpinConfiguration 2 × SpinConfiguration 2) : ℝ := E (y.2, y.1) ^ 2
  have hΦ : Measurable Φ := (hE.comp measurable_swap).pow_const 2
  have hm := (joint_measurable (box (2 * r) : Set Site) (far x r)
    (continuous_shift x).measurable).aemeasurable (μ := ν.toMeasure)
  have h₁ : ∫ σ, E (shift x σ, σ) ^ 2 ∂ν.toMeasure =
      ∫ y, Φ y ∂jointLaw (box (2 * r)) (far x r) (shift x) ν := by
    rw [jointLaw, integral_map hm hΦ.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun σ => by simp only [Φ, hwa, hwb])
  let Q := (seenLaw (far x r) out).prod (seenLaw (box (2 * r)) (freeLaw (box (4 * r))))
  have hQ : Integrable Φ Q := Integrable.of_bound hΦ.aestronglyMeasurable 4 (.of_forall fun y => hb _)
  have h₂ : ∫ y, Φ y ∂jointLaw (box (2 * r)) (far x r) (shift x) ν ≤ K * ∫ y, Φ y ∂Q := by
    refine (integral_mono_measure hl (.of_forall fun y => sq_nonneg _)
      (hQ.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal hK.le, smul_eq_mul]
  have h₃ : ∫ y, Φ y ∂Q ≤ δ := by
    rw [integral_prod _ hQ]
    refine (integral_mono hQ.integral_prod_left (integrable_const δ) fun y => ?_).trans_eq ?_
    · obtain ⟨j, hj, h⟩ := hone y
      have hy : ∫ w, Φ (y, w) ∂seenLaw (box (2 * r)) (freeLaw (box (4 * r))) =
          defect x r F (X j) y := by
        have hy' := integral_map (f := fun w => Φ (y, w))
          (reset_measurable (box (2 * r) : Set Site)).aemeasurable
          (μ := (freeLaw (box (4 * r))).toMeasure)
          (hΦ.comp measurable_prodMk_left).aestronglyMeasurable
        rw [seenLaw, hy']
        refine integral_congr_ae (.of_forall fun w => ?_)
        simp only [Φ, hwa, h]
      exact hy.trans_le hj.1
    · rw [integral_const, probReal_univ, one_smul]
  rw [h₁]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₃ hK.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
