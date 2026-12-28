module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Gaussian
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! Integrate the observed Gaussian likelihood along the history
of a walk. At every depleted radius the report contributes at most
one. The remaining integral is precisely the ordinary bridge mass
that avoids the pinned spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
variable {K : Type} [Fintype K]
namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (ξ : I → Spin 2)

theorem output_mass {q : I → ℝ} (hq : 0 ≤ q) (ht : q ≤ 1) :
    (∫⁻ y, ENNReal.ofReal ((A.tilt g S ξ y).mass q)) ≤
      ENNReal.ofReal (fixedVacuum g S ξ q) := by
  have he (y : K → ℝ) : ENNReal.ofReal ((A.tilt g S ξ y).mass q) =
      ∫⁻ η, ENNReal.ofReal (A.weight g S ξ y q η) ∂LeeYang.prior I 2 := by
    let H := A.tilt g S ξ y
    exact ofReal_integral_eq_lintegral_ofReal
      ((H.weight_cont q).integrable_of_hasCompactSupport (.of_compactSpace _))
      (Eventually.of_forall fun η => (H.positive q η).le)
  have hm : Measurable (fun z : (K → ℝ) × (I → Spin 2) =>
      ENNReal.ofReal (A.weight g S ξ z.1 q z.2)) :=
    ((A.joint_cont g S).comp (show Continuous (fun z : (K → ℝ) × (I → Spin 2) =>
      (ξ,z.1,q,z.2)) by fun_prop)).measurable.ennreal_ofReal
  have hc : Continuous (fun η => density g q (splice S η ξ)) :=
    (density_cont g).comp (continuous_const.prodMk
      ((continuous_splice S).comp (continuous_id.prodMk continuous_const)))
  rw [lintegral_congr he, lintegral_lintegral_swap hm.aemeasurable, fixedVacuum,
    ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (Eventually.of_forall fun _ => (density_pos g q _).le)]
  refine lintegral_mono fun η => ?_
  simp only [weight, ENNReal.ofReal_mul (density_pos g q _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_of_le_one_right zero_le (A.likelihood_total hq ht _)

theorem output_walk (a b : I) :
    (∫⁻ y, restrictedMass g S (A.tilt g S ξ y).mass a b) ≤
      restrictedMass g S (fixedVacuum g S ξ) a b := by
  let := avoiding_finite g S a b
  have hc : Continuous (fixedVacuum g S ξ) :=
    (fixed_cont g S).comp (continuous_const.prodMk continuous_id)
  rw [← avoiding_eval g S a b hc]
  refine le_trans (lintegral_congr (fun y =>
    (avoiding_eval g S a b (A.tilt g S ξ y).mass_cont).symm)).le ?_
  have hm : Measurable (fun z : (K → ℝ) × History I =>
      ENNReal.ofReal ((A.tilt g S ξ z.1).mass (z.2 0))) :=
    ((A.evidence_cont g S).measurable.comp (measurable_const.prodMk
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [(Walk.paths_bound g a b (h := initial 1) zero_le_one).filter_mono
    (ae_mono (avoiding_le g S a b))] with u hu
  exact A.output_mass g S ξ hu.1 hu.2

/-- The integral uses Haar measure on the pinned spins and Lebesgue
measure on the whole report. The covariance includes its evidence. -/
theorem average_covariance (i j : Fin 2) {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    (∫⁻ ξ, ∫⁻ y, ENNReal.ofReal |2 * (A.tilt g S ξ y).covariance i j a b|
      ∂volume ∂LeeYang.prior I 2) / ENNReal.ofReal (vacuum g 1) ≤ misses g S a b := by
  rw [misses, ← average_walk g S a b]
  apply ENNReal.div_le_div_right
  refine lintegral_mono fun ξ => le_trans ?_ (A.output_walk g S ξ a b)
  exact lintegral_mono fun y => (A.tilt g S ξ y).covariance_le i j ha hb

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
