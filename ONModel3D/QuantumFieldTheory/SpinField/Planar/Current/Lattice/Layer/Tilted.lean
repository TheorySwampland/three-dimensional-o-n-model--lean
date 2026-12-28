module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Average
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-!
# Conditional covariances in a planar field

Fix the spins of an observed set and add a planar field on all sites.
The covariance of two spins, weighted by its partition function and
averaged over the observed spins, is bounded by the ordinary paths
that avoid the observed set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (prior)
open StatisticalMechanics.LayerBridge.Capacity
open StatisticalMechanics.FixedCenter.Five (Heat.pdf Heat.pdf_pos)
open NonGaussian.Bridge
open NonGaussian.Bridge.Prediction
open NonGaussian.Bridge.Chain (variance)
open Planar.Scaling.Equator.Window.Bridge (Channel Tilt)
open scoped Topology ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) (S : Finset I) {q : I → ℝ}

/-- Every component of every spin is read once. -/
def reader (I : Type) [Fintype I] : Channel I (I × Fin 2) := Channel.paired id fun _ => 1

/-- The field as a report of the reader. -/
def report (h : I → Fin 2 → ℝ) (k : I × Fin 2) : ℝ := h k.1 k.2

/-- The constant between the likelihood and the exponential of the field. -/
def unit (h : I → Fin 2 → ℝ) : ℝ :=
  Heat.pdf 1 0 (report h) * Real.exp (-((reader I).energy / 2))

omit [DecidableEq I] in
theorem unit_pos (h : I → Fin 2 → ℝ) : 0 < unit h :=
  mul_pos (Heat.pdf_pos one_pos _ _) (Real.exp_pos _)

omit [DecidableEq I] in
theorem likelihood_eq (h : I → Fin 2 → ℝ) (q : I → ℝ) (σ : I → Spin 2) :
    (reader I).likelihood (report h) q σ = unit h * Real.exp (field h q σ) := by
  have he : (reader I).pairing (report h) q σ = field h q σ := by
    rw [Channel.pairing, Fintype.sum_prod_type, field]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change h i c * (Real.sqrt (q i) * (1 * coord c i σ)) = _
    ring
  rw [Channel.likelihood, he, sub_eq_add_neg, Real.exp_add, unit]
  ring

/-- The conditional law in the field. -/
def tilted (h : I → Fin 2 → ℝ) (ξ : I → Spin 2) : Tilt g S :=
  (reader I).tilt g S ξ (report h)

/-- The growth factor of the partition function. -/
def growth (h : I → Fin 2 → ℝ) : ℝ := 2 * Real.exp (4 * variance g (size h) 1)

omit [DecidableEq I] in
theorem growth_pos (h : I → Fin 2 → ℝ) : 0 < growth g h := by unfold growth; positivity

theorem tilted_mass_eq (h : I → Fin 2 → ℝ) (ξ : I → Spin 2) (q : I → ℝ) :
    (tilted g S h ξ).mass q = ∫ η, density g q (splice S η ξ) *
      (unit h * Real.exp (field h q (splice S η ξ))) ∂prior I 2 := by
  simp only [← likelihood_eq]
  rfl

theorem tilted_cont (h : I → Fin 2 → ℝ) (q : I → ℝ) :
    Continuous fun ξ => (tilted g S h ξ).mass q := by
  have hc : Continuous fun ξ : I → Spin 2 => (ξ, report h, q) := by fun_prop
  have he := ((reader I).evidence_cont g S).comp hc
  exact he

theorem tilted_mass (h : I → Fin 2 → ℝ) (hq : q ≤ 1) :
    (∫⁻ ξ, ENNReal.ofReal ((tilted g S h ξ).mass q) ∂prior I 2) ≤
      ENNReal.ofReal (unit h * growth g h) * ENNReal.ofReal (vacuum g q) := by
  let F (σ : I → Spin 2) : ℝ := density g q σ * (unit h * Real.exp (field h q σ))
  have hf : Continuous (field h q) := by
    unfold field coord
    fun_prop
  have hF : Continuous F :=
    ((density_cont g).comp (show Continuous fun σ : I → Spin 2 => (q, σ) by fun_prop)).mul
      (continuous_const.mul (Real.continuous_exp.comp hf))
  have hm : Continuous fun ξ => (tilted g S h ξ).mass q := tilted_cont g S h q
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun ξ => ((tilted g S h ξ).mass_pos q).le)]
  have he : (∫ ξ, (tilted g S h ξ).mass q ∂prior I 2) = ∫ σ, F σ ∂prior I 2 :=
    (integral_congr_ae (.of_forall fun ξ => tilted_mass_eq g S h ξ q)).trans
      (average_splice S (F := F) hF)
  rw [he, ← ENNReal.ofReal_mul (mul_pos (unit_pos h) (growth_pos g h)).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : (∫ σ, F σ ∂prior I 2) =
      unit h * ∫ σ, density g q σ * Real.exp (field h q σ) ∂prior I 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [F]
    ring
  rw [hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((partition_field_le g h hq).trans_eq (mul_comm _ _))
    (unit_pos h).le

theorem tilted_walk (h : I → Fin 2 → ℝ) (a b : I) :
    (∫⁻ ξ, restrictedMass g S (tilted g S h ξ).mass a b ∂prior I 2) ≤
      ENNReal.ofReal (unit h * growth g h) * restrictedMass g S (vacuum g) a b := by
  let := avoiding_finite g S a b
  rw [← avoiding_eval g S a b (continuous_vacuum g), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_congr fun ξ =>
    (avoiding_eval g S a b (tilted g S h ξ).mass_cont).symm).le ?_
  have hm : Measurable fun z : (I → Spin 2) × History I =>
      ENNReal.ofReal ((tilted g S h z.1).mass (z.2 0)) :=
    (((reader I).evidence_cont g S).measurable.comp
      (show Measurable fun z : (I → Spin 2) × History I => (z.1, report h, z.2 0) from
        measurable_fst.prodMk (measurable_const.prodMk
          ((measurable_pi_apply 0).comp measurable_snd)))).ennreal_ofReal
  rw [lintegral_lintegral_swap (μ := prior I 2) (ν := avoiding g S a b)
    (f := fun ξ u => ENNReal.ofReal ((tilted g S h ξ).mass (u 0))) hm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [(Walk.paths_bound g a b (h := initial 1) zero_le_one).filter_mono
    (ae_mono (avoiding_le g S a b))] with u hu
  exact tilted_mass g S h hu.2

/-- The averaged covariance of two spins in the field. -/
theorem tilted_covariance (h : I → Fin 2 → ℝ) (i j : Fin 2) {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    (∫⁻ ξ, ENNReal.ofReal |2 * (tilted g S h ξ).covariance i j a b| ∂prior I 2) ≤
      ENNReal.ofReal (unit h * growth g h * vacuum g 1) * misses g S a b := by
  refine (lintegral_mono fun ξ => (tilted g S h ξ).covariance_le i j ha hb).trans
    ((tilted_walk g S h a b).trans (le_of_eq ?_))
  have hv := vacuum_pos g 1
  rw [misses, ENNReal.ofReal_mul (mul_pos (unit_pos h) (growth_pos g h)).le, mul_assoc,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_ne_top]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
