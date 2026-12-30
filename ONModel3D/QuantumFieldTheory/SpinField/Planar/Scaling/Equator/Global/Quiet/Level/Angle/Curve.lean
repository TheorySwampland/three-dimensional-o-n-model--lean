module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Band
import UniqueCFT.Conformal.Domain.PlaneBoundaryIntegral

/-! Integrating the slices of a Euclidean test in a heat gap gives
a leading point Laplace factor and the heat on the remaining test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.HeatGap

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation
open UniqueCFT.GNS.Spectrum.Wick (physics physicsEval physicsEval_apply exists_compact_integral
  spatial spatialTest spatialTest_apply spatialTest_zero packetTest packetTest_formula
  insertFrequency realPhase damping totalTail pointLaplace pointLaplace_slices)
open scoped Topology

variable {m : ℕ} {s : ℝ} (g : HeatGap s) (ψ : Test 2 m) {f : RealTest}

/-- Time support of the leading factor in the interior of the interval. -/
def Inside (f : RealTest) : Prop := ∀ x ∈ tsupport ⇑f, x 0 ∈ Ioo g.a g.b

theorem curve_zero {t : ℝ} (ht : t ∉ (fun x : Point 2 => x 0) '' tsupport ⇑f) :
    g.curve ψ f t = 0 := by
  unfold curve packetTest
  rw [spatialTest_zero f ht]
  simp

theorem curve_compact (hf : HasCompactSupport ⇑f) : HasCompactSupport (g.curve ψ f) :=
  HasCompactSupport.of_support_subset_isCompact (hf.image (continuous_apply 0))
    fun _ ht => by_contra fun h => ht (g.curve_zero ψ h)

theorem curve_factor {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (b : Mark hm) (t : ℝ) :
    g.curve ψ b.test t = (b.temporal t : ℂ) • packetTest b.plate 0 0 (g.cut t) (s - g.cut t) ψ := by
  have he : spatialTest b.test t = (b.temporal t : ℂ) • spatialTest b.plate 0 :=
    SchwartzMap.ext fun y => by
      rw [spatialTest_apply,smul_apply,smul_eq_mul,spatialTest_apply,b.spatial_test]
  simp only [curve,packetTest,he,SchwartzMap.tensorProduct_smul_left,
    SchwartzMap.prependField_smul_right,map_smul]

theorem functional_eq (L : Test 2 (m+1) →L[ℂ] ℂ) :
    g.functional ψ L f = ∫ t in g.a..g.b, L (g.curve ψ f t) := rfl

theorem functional_full (L : Test 2 (m+1) →L[ℂ] ℂ) (h : g.Inside f) :
    g.functional ψ L f = ∫ t : ℝ, L (g.curve ψ f t) := by
  rw [g.functional_eq, intervalIntegral.integral_of_le g.ordered]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  have hx : t ∉ (fun x : Point 2 => x 0) '' tsupport ⇑f := by
    rintro ⟨x,hx,rfl⟩
    exact ht ⟨(h _ hx).1,(h _ hx).2.le⟩
  rw [g.curve_zero ψ hx,map_zero]

theorem curve_physics (h : g.Inside f) (t : ℝ) {p : Config 2 (m+1)} (hp : p ∈ Momenta (m+1)) :
    physics (g.curve ψ f t) p = damping t (p 0 0) * spatial f t (Fin.tail (p 0)) *
      (damping s (totalTail (Fin.tail p)) * physics ψ (Fin.tail p)) := by
  by_cases ht : t ∈ (fun x : Point 2 => x 0) '' tsupport ⇑f
  · have he : g.cut t = t := g.cut_eq (by obtain ⟨x,hx,rfl⟩ := ht; exact Ioo_subset_Icc_self (h _ hx))
    have hd : damping t (p 0 0 + totalTail (Fin.tail p)) * damping (s-t) (totalTail (Fin.tail p)) =
        damping t (p 0 0) * damping s (totalTail (Fin.tail p)) := by
      simp only [damping,← Complex.exp_add,Complex.ofReal_add,Complex.ofReal_sub]
      congr 1
      ring
    rw [curve,packetTest_formula _ _ _ (g.pos _) (g.gap _) _ _ (Momenta.positive hp),insertFrequency,
      he,hd,show realPhase 0 (p 0 0) = 1 by simp [realPhase]]
    ring
  · rw [g.curve_zero ψ ht,map_zero,← spatialTest_apply,spatialTest_zero f ht]
    simp

/-- The inserted test and its cone values. -/
theorem exists_integral (hf : HasCompactSupport ⇑f) (h : g.Inside f) :
    ∃ χ : Test 2 (m+1), (∀ p ∈ Momenta (m+1), physics χ p = pointLaplace f (p 0) *
      (damping s (totalTail (Fin.tail p)) * physics ψ (Fin.tail p))) ∧
      ∀ L : Test 2 (m+1) →L[ℂ] ℂ, L χ = g.functional ψ L f := by
  have hc : Continuous (g.curve ψ f) :=
    (g.continuous_curve ψ).uncurry_left f
  obtain ⟨χ,hχ⟩ := exists_compact_integral hc (g.curve_compact ψ hf)
  refine ⟨χ,fun p hp => (hχ (physicsEval p)).trans ?_,fun L => (hχ L).trans (g.functional_full ψ L h).symm⟩
  rw [pointLaplace_slices f hf,← integral_mul_const]
  exact integral_congr_ae (.of_forall fun t => g.curve_physics ψ h t hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.HeatGap
