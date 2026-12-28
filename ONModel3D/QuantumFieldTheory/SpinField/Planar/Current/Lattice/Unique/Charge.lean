module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Value

/-!
# The charge identity for square-integrable functions

Pair the vector with the gradient of a test function whose gradient stays
away from an open region. The test may take different constant values on
different parts of the region. The pairing with every square-integrable
function of the region vanishes.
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
open Stress.Shear.Net.Window (mass)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}
    {r : Spacing} {F : Space μ} {U : Set (Point 2)} {ξ : RealTest}


/-- One partial derivative of a test function. -/
@[expose] def slope (ξ : RealTest) (i : Fin 3) (x : Point 2) : ℝ := fderiv ℝ ⇑ξ x (Pi.single i 1)

theorem slope_continuous (ξ : RealTest) (i : Fin 3) : Continuous (slope ξ i) :=
  ((ξ.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem slope_support {i : Fin 3} {x : Point 2} (h : slope ξ i x ≠ 0) :
    x ∈ tsupport (fderiv ℝ ⇑ξ) :=
  subset_tsupport _ fun h0 => h (by rw [slope, h0]; rfl)

theorem slope_integrable (hξ : HasCompactSupport ⇑ξ) (i : Fin 3) {u : Point 2 → ℝ}
    (hu : ContinuousOn u (tsupport (fderiv ℝ ⇑ξ))) : Integrable fun x => slope ξ i x * u x := by
  have hT : IsCompact (tsupport (fderiv ℝ ⇑ξ)) := hξ.fderiv (𝕜 := ℝ)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp
    (((slope_continuous ξ i).continuousOn.mul hu).integrableOn_compact hT)
  exact slope_support (left_ne_zero_of_mul hx)

private theorem apart_charge {D : VectorKernel} {v : Fin 3 → Magnetic K Δ} (hD : Neutral K Δ D v)
    (hξ : HasCompactSupport ⇑ξ) (hs : tsupport (fderiv ℝ ⇑ξ) ⊆ clear U r) (hU : IsOpen U)
    {a : Block} (ha : Within U a) (hd : Apart a) :
    ∑ i, ∫ x, slope ξ i x * ∫ y : Config 2 a.n, mass a.f y * D i a.n a.l x y = 0 := by
  have hT : IsCompact (tsupport (fderiv ℝ ⇑ξ)) := hξ.fderiv (𝕜 := ℝ)
  have hi (i : Fin 3) : Integrable (Function.uncurry fun (x : Point 2) (y : Config 2 a.n) =>
      slope ξ i x * (mass a.f y * D i a.n a.l x y)) (volume.prod volume) := by
    have hc : ContinuousOn (fun p : Point 2 × Config 2 a.n =>
        slope ξ i p.1 * (mass a.f p.2 * D i a.n a.l p.1 p.2))
        (tsupport (fderiv ℝ ⇑ξ) ×ˢ {y | ∀ k, y k ∈ tsupport ⇑(a.f k)}) :=
      ((slope_continuous ξ i).comp continuous_fst).continuousOn.mul
        ((integrand_continuous hD i ha hd).mono fun p hp => ⟨hs hp.1, trivial⟩)
    refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).mp
      (hc.integrableOn_compact (hT.prod (box_compact ha)))
    exact ⟨slope_support (left_ne_zero_of_mul hp),
      mass_support (left_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩
  have he (i : Fin 3) : (∫ x, slope ξ i x * ∫ y : Config 2 a.n, mass a.f y * D i a.n a.l x y) =
      ∫ y : Config 2 a.n, ∫ x, slope ξ i x * (mass a.f y * D i a.n a.l x y) := by
    rw [← integral_integral_swap (hi i)]
    exact integral_congr_ae (Eventually.of_forall fun x => (integral_const_mul _ _).symm)
  simp only [he]
  have hj (i : Fin 3) : Integrable fun y : Config 2 a.n =>
      ∫ x, slope ξ i x * (mass a.f y * D i a.n a.l x y) := (hi i).integral_prod_right
  rw [← integral_finsetSum _ fun i _ => hj i]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : mass a.f y = 0
  · simp [hy]
  have hU' (x : Point 2) (hx : x ∈ U) : fderiv ℝ ⇑ξ x = 0 := by
    by_contra hne
    have h := hs (subset_tsupport _ hne) x hx
    rw [sub_self, Stress.Geometry.interaction_radius] at h
    have h0 : radius (0 : Point 2) = 0 := by simp [radius]
    exact (h0 ▸ h).not_gt r.property
  have hinj : Function.Injective y := fun j k hjk => by
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (mass_support hy j) (hjk ▸ mass_support hy k)
  have hz := hD.charge a.n a.l y hinj ξ hξ fun k =>
    Filter.mem_of_superset (hU.mem_nhds ((ha k).2 (mass_support hy k))) hU'
  calc
    _ = ∑ i, mass a.f y * ∫ x, slope ξ i x * D i a.n a.l x y := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)
    _ = 0 := by
      rw [← Finset.mul_sum]
      exact mul_eq_zero_of_right _ hz

/-- No function of the region sees the vector through such a test. -/
theorem value_charge (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ) {D : VectorKernel}
    {v : Fin 3 → Magnetic K Δ} (hD : Neutral K Δ D v) (hU : IsOpen U)
    (hξ : HasCompactSupport ⇑ξ) (hs : tsupport (fderiv ℝ ⇑ξ) ⊆ clear U r)
    (hF : F ∈ regionSpace hm U) :
    ∑ i, ∫ x, slope ξ i x * value K hm Δ (v i) r F x = 0 := by
  have hint {G : Space μ} (hG : G ∈ regionSpace hm U) (i : Fin 3) :
      Integrable fun x => slope ξ i x * value K hm Δ (v i) r G x :=
    slope_integrable hξ i ((value_continuous hν hS h hm hD i hU hG).mono hs)
  have hcongr {f g : Point 2 → ℝ} (i : Fin 3) (hfg : ∀ x ∈ clear U r, f x = g x) :
      (∫ x, slope ξ i x * f x) = ∫ x, slope ξ i x * g x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : slope ξ i x = 0
    · simp only [hx, zero_mul]
    · exact congrArg (slope ξ i x * ·) (hfg x (hs (slope_support hx)))
  have hspan : ∀ G ∈ Submodule.span ℝ {P | ∃ a : Block, Within U a ∧ Apart a ∧ P = raw hm a},
      G ∈ regionSpace hm U ∧ ∑ i, ∫ x, slope ξ i x * value K hm Δ (v i) r G x = 0 := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨a, ha, hd, rfl⟩ := hG
      have hmem := raw_mem hm ha
      refine ⟨hmem, (Finset.sum_congr rfl fun i _ => hcongr i fun x hx => ?_).trans
        (apart_charge hD hξ hs hU ha hd)⟩
      rw [value_eq hm (v i) (mem_outer hm Δ hmem hx)]
      exact reading_apart hν hS h hm hD i (ha.mono fun y hy => hx y hy) hd _ rfl
    | zero =>
      refine ⟨Submodule.zero_mem _, Finset.sum_eq_zero fun i _ => ?_⟩
      rw [hcongr i (g := fun _ => 0) fun x _ => ?_]
      · simp
      · have := value_smul hm (v i) (0 : ℝ) (Submodule.zero_mem (outerSpace hm Δ x r))
        rwa [zero_smul, zero_mul] at this
    | add G H _ _ hG hH =>
      refine ⟨Submodule.add_mem _ hG.1 hH.1, ?_⟩
      calc
        _ = ∑ i, ((∫ x, slope ξ i x * value K hm Δ (v i) r G x) +
            ∫ x, slope ξ i x * value K hm Δ (v i) r H x) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← integral_add (hint hG.1 i) (hint hH.1 i), hcongr i fun x hx =>
            value_add hm (v i) (mem_outer hm Δ hG.1 hx) (mem_outer hm Δ hH.1 hx)]
          exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
        _ = 0 := by rw [Finset.sum_add_distrib, hG.2, hH.2, add_zero]
    | smul c G _ hG =>
      refine ⟨Submodule.smul_mem _ c hG.1, ?_⟩
      rw [← mul_zero c, ← hG.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul, hcongr i fun x hx =>
        value_smul hm (v i) c (mem_outer hm Δ hG.1 hx)]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)
  have hF' := hF
  rw [regionSpace_eq_apart hm h.moments hU] at hF'
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hF'
  have hone (i : Fin 3) : Integrable (slope ξ i) := by
    simpa only [mul_one] using slope_integrable hξ i (u := fun _ => 1) continuousOn_const
  let C (i : Fin 3) := (∫ x, |slope ξ i x|) * ((r.val ^ 2)⁻¹ * ‖v i‖)
  have hdiff (k : ℕ) : |∑ i, ∫ x, slope ξ i x * value K hm Δ (v i) r F x| ≤
      ∑ i, C i * ‖F - g k‖ := by
    have hk := hspan _ (hg k)
    rw [← sub_zero (∑ i, ∫ x, slope ξ i x * value K hm Δ (v i) r F x), ← hk.2,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← integral_sub (hint hF i) (hint hk.1 i)]
    refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => abs_nonneg _)
      ((hone i).abs.mul_const ((r.val ^ 2)⁻¹ * (‖v i‖ * ‖F - g k‖)))
      (Eventually.of_forall fun x => ?_))).trans_eq ?_
    · dsimp only
      by_cases hx : slope ξ i x = 0
      · simp [hx]
      · have hx' := hs (slope_support hx)
        rw [← mul_sub, ← value_sub hm (v i) (mem_outer hm Δ hF hx') (mem_outer hm Δ hk.1 hx'),
          abs_mul]
        exact mul_le_mul_of_nonneg_left (value_bound hν hS h hm (v i) r _ x) (abs_nonneg _)
    · rw [integral_mul_const]
      simp only [C]
      ring
  have hz : Tendsto (fun k => ∑ i, C i * ‖F - g k‖) atTop (𝓝 0) := by
    have hn := ((tendsto_const_nhds (x := F)).sub hlim).norm
    rw [sub_self, norm_zero] at hn
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ => hn.const_mul (C i)
  exact abs_nonpos_iff.mp (ge_of_tendsto' hz hdiff)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
