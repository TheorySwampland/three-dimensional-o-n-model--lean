module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Local

/-!
# Moving a magnetic product

A product of windows depends continuously in square mean on its center.
Its norm does not change, and its pairing with the product at a fixed
center converges by dominated convergence of the magnetic moments.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Shear.Net.Window (mass moment density)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply placeTest_compact placeTest_support)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}


/-- One nonnegative test bounds all translates by at most one unit. -/
private theorem exists_majorant (Δ : ℝ) (r : Spacing) (x₀ : Point 2) {f : RealTest}
    (hf : HasCompactSupport ⇑f) : ∃ g : RealTest, HasCompactSupport ⇑g ∧
      ∀ x ∈ Metric.closedBall x₀ 1, ∀ y, |placeTest Δ r x f y| ≤ g y := by
  let A := (fun p : Point 2 × Point 2 => r.val • p.1 + p.2) ''
    (tsupport ⇑f ×ˢ Metric.closedBall x₀ 1)
  have hA : IsCompact A :=
    (hf.isCompact.prod (isCompact_closedBall x₀ 1)).image (by fun_prop)
  obtain ⟨g, hg, -, hg₀, -, hg₁⟩ := exists_plateau hA isOpen_univ (Set.subset_univ A)
  obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous f.continuous
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hr : 0 ≤ r.val ^ (Δ - 3) := Real.rpow_nonneg r.property.le _
  refine ⟨(r.val ^ (Δ - 3) * C) • g, hg.comp_left (g := fun y : ℝ => (r.val ^ (Δ - 3) * C) * y)
    (mul_zero _), fun x hx y => ?_⟩
  change _ ≤ (r.val ^ (Δ - 3) * C) * g y
  by_cases hy : y ∈ A
  · rw [hg₁.self_of_nhdsSet y hy, mul_one, placeTest_apply, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hC _) hr
  · have h0 : placeTest Δ r x f y = 0 := by
      by_contra hne
      obtain ⟨u, hu, rfl⟩ := placeTest_support Δ r x hf (subset_tsupport _ hne)
      exact hy ⟨(u, x), ⟨hu, hx⟩, rfl⟩
    rw [h0, abs_zero]
    exact mul_nonneg (mul_nonneg hr hC₀) (hg₀ y)

/-- The product is strongly continuous in its center. -/
theorem place_continuous (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) {a : Block} (ha : a.compact) (r : Spacing) :
    Continuous fun x : Point 2 => raw hm (a.place Δ r x) := by
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  choose g hg hgb using fun k : Fin a.n => exists_majorant Δ r x₀ (ha k)
  let f (y : Point 2) (k : Fin a.n) : RealTest := placeTest Δ r y (a.f k)
  have hf (y k) : HasCompactSupport ⇑(f y k) := placeTest_compact Δ r y (ha k)
  have hinner (y : Point 2) : ⟪raw hm (a.place Δ r y),raw hm (a.place Δ r x₀)⟫ =
      ∫ p, density K a.l (f y) a.l (f x₀) p := (moment hm h a.l (hf y) a.l (hf x₀)).2.symm
  have hlim : Tendsto (fun j => ⟪raw hm (a.place Δ r (x j)),raw hm (a.place Δ r x₀)⟫) atTop
      (𝓝 ⟪raw hm (a.place Δ r x₀),raw hm (a.place Δ r x₀)⟫) := by
    simp only [hinner]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => ‖density K a.l g a.l (f x₀) p‖)
      (Eventually.of_forall fun j => (moment hm h a.l (hf (x j)) a.l (hf x₀)).1.aestronglyMeasurable)
      ?_ (moment hm h a.l hg a.l (hf x₀)).1.norm (Eventually.of_forall fun p => ?_)
    · filter_upwards [hx.eventually (Metric.closedBall_mem_nhds x₀ one_pos)] with j hj
      refine Eventually.of_forall fun p => ?_
      simp only [density, norm_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (norm_nonneg _)
      simp only [mass, Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ =>
        (hgb k (x j) hj (p.1 k)).trans (le_abs_self _)
    · simp only [density]
      refine Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
      simp only [mass]
      refine tendsto_finsetProd _ fun k _ => ?_
      simp only [f, placeTest_apply]
      exact (((a.f k).continuous.comp (Scaling.Dilation.space r).symm.continuous).tendsto _ |>.comp
        (tendsto_const_nhds.sub hx)).const_mul _
  have hnorm (y : Point 2) : ‖raw hm (a.place Δ r y)‖ = ‖raw hm a‖ := place_norm hm hc ha r y
  have hsq : Tendsto (fun j => ‖raw hm (a.place Δ r (x j)) - raw hm (a.place Δ r x₀)‖ ^ 2)
      atTop (𝓝 0) := by
    have ht := (hlim.const_mul 2).const_sub (2 * ‖raw hm a‖ ^ 2)
    rw [real_inner_self_eq_norm_sq, hnorm, sub_self] at ht
    refine ht.congr fun j => ?_
    rw [norm_sub_sq_real, hnorm, hnorm]
    ring
  change Tendsto (fun j => raw hm (a.place Δ r (x j))) atTop (𝓝 (raw hm (a.place Δ r x₀)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
