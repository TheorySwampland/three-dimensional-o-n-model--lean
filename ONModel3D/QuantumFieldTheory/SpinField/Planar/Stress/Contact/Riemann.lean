module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
import NonzeroQFT.JointMeasureRiemann

/-! A continuous compactly supported weight turns a uniform estimate on separated
lattice words into convergence of their Riemann sums. The support may
involve all coordinates, as it does after removing the collision region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open ConstructiveQFT.Model.Ising3D.ScalingLimit (tendsto_joint_latticeRiemannSum)

namespace ContactGrid

variable {n : ℕ} {a : ℕ → Spacing} {F G : Config 2 n → ℝ}

/-- Only finitely many lattice tuples have physical positions in a compact set. -/
theorem finite_grid (b : Spacing) {L : Set (Config 2 n)} (hL : IsCompact L) :
    {x : Fin n → Site | position b ∘ x ∈ L}.Finite := by
  obtain ⟨M, _, hM⟩ := hL.isBounded.exists_pos_norm_le
  refine (Fintype.piFinset (fun _ : Fin n => box ⌈M / b.val⌉₊)).finite_toSet.subset ?_
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Fintype.mem_piFinset.mpr
  intro j
  have h := (norm_le_pi_norm (position b (x i)) j).trans
    ((norm_le_pi_norm (position b ∘ x) i).trans (hM _ hx))
  rw [position, Real.norm_eq_abs, abs_mul, abs_of_pos b.property] at h
  rw [Finset.mem_Icc]
  exact_mod_cast abs_le.mp (((le_div_iff₀' b.property).mpr h).trans (Nat.le_ceil _))

/-- One cell volume per insertion. -/
def gridSum (b : Spacing) (w : Config 2 n → ℝ) (X : (Fin n → Site) → ℝ) : ℝ :=
  ∑' x, b.val ^ (3 * n) * (w (position b ∘ x) * X x)

theorem summable_weight (b : Spacing) (hF : HasCompactSupport F)
    (X : (Fin n → Site) → ℝ) :
    Summable (fun x => b.val ^ (3 * n) * (F (position b ∘ x) * X x)) := by
  classical
  refine summable_of_ne_finset_zero (s := (finite_grid b hF).toFinset) fun x hx => ?_
  have hn : position b ∘ x ∉ tsupport F := fun h => hx ((finite_grid b hF).mem_toFinset.mpr h)
  rw [image_eq_zero_of_notMem_tsupport hn, zero_mul, mul_zero]

theorem continuous_product (hc : Continuous F) (hi : ∀ y ∈ tsupport F, Function.Injective y)
    (hg : ContinuousOn G {y | Function.Injective y}) :
    Continuous (fun y => F y * G y) := by
  refine continuous_of_tsupport fun y hy => hc.continuousAt.mul ?_
  exact hg.continuousAt ((isOpen_injective_config n).mem_nhds
    (hi y (tsupport_mul_subset_left hy)))

/-- The cubature error due to changing the kernel is bounded by the
uniform error times the mass of the absolute test. -/
theorem gridSum_error (b : Spacing) (hF : HasCompactSupport F)
    {X Y : (Fin n → Site) → ℝ} {δ : ℝ}
    (h : ∀ x, position b ∘ x ∈ tsupport F → |X x - Y x| ≤ δ) :
    ‖gridSum b F X - gridSum b F Y‖ ≤
      (∑' x, b.val ^ (3 * n) * ‖F (position b ∘ x)‖) * δ := by
  have hs := (summable_weight b hF X).sub (summable_weight b hF Y)
  rw [gridSum, gridSum, ← (summable_weight b hF X).tsum_sub (summable_weight b hF Y),
    ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  have hu := summable_weight b hF.norm (fun _ => δ)
  simp only [← mul_assoc] at hu
  refine Summable.tsum_le_tsum (fun x => ?_) hs.norm hu
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul,
    Real.norm_of_nonneg (pow_nonneg b.property.le _), ← mul_assoc, Real.norm_eq_abs (X x - Y x)]
  by_cases hx : position b ∘ x ∈ tsupport F
  · exact mul_le_mul_of_nonneg_left (h x hx)
      (mul_nonneg (pow_nonneg b.property.le _) (norm_nonneg _))
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, zero_mul, zero_mul]

theorem tendsto_sample (ha : Vanishing a) (hc : Continuous F) (hf : HasCompactSupport F) :
    Tendsto (fun k => ∑' x : Fin n → Site, (a k).val ^ (3 * n) * F (position (a k) ∘ x))
      atTop (𝓝 (∫ y, F y)) :=
  tendsto_joint_latticeRiemannSum (a := fun k => (a k).val)
    ⟨fun k => (a k).property, ha⟩ hc hf

theorem tendsto_gridSum (ha : Vanishing a) (hc : Continuous F) (hf : HasCompactSupport F)
    (hi : ∀ y ∈ tsupport F, Function.Injective y)
    (hg : ContinuousOn G {y | Function.Injective y}) {X : ℕ → (Fin n → Site) → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ x, position (a k) ∘ x ∈ tsupport F →
      |X k x - G (position (a k) ∘ x)| < δ) :
    Tendsto (fun k => gridSum (a k) F (X k)) atTop (𝓝 (∫ y, F y * G y)) := by
  let Y (k : ℕ) (x : Fin n → Site) := G (position (a k) ∘ x)
  have ht : Tendsto (fun k => gridSum (a k) F (Y k)) atTop (𝓝 (∫ y, F y * G y)) :=
    tendsto_sample ha (continuous_product hc hi hg) (hf.mul_right (f' := G))
  obtain ⟨M, hM⟩ := (tendsto_sample ha hc.norm hf.norm).bddAbove_range
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2 / (|M| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [h δ hδ, Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)] with k hk hk'
  refine lt_of_le_of_lt (dist_triangle _ (gridSum (a k) F (Y k)) _) ?_
  refine lt_of_lt_of_eq (add_lt_add ?_ hk') (add_halves ε)
  rw [dist_eq_norm]
  refine (gridSum_error (a k) hf (δ := δ) (fun x hx => (hk x hx).le)).trans_lt ?_
  have hu := lt_of_le_of_lt ((hM (Set.mem_range_self k)).trans (le_abs_self M))
    (lt_add_one |M|)
  exact (mul_lt_mul_of_pos_right hu hδ).trans_eq (mul_div_cancel₀ _ (by positivity))

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
