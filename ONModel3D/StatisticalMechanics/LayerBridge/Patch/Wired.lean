module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Common
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Chord
import Mathlib.MeasureTheory.Group.Integral

/-! The angle density for a uniformly chosen common boundary phase,
os/vector/bridge.md, lines 21–34 and 95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)

variable {N : ℕ+} {i j : Fin N} (hij : i ≠ j) (β : ℝ) (D : Finset Site)

private theorem continuous_phase {X : Type*} [TopologicalSpace X]
    {a : X → Circle} {z : X → ↥D → Circle} (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => (fun _ : ↥D => a x) * z x) :=
  (continuous_pi (fun _ : ↥D => ha)).mul hz

theorem continuous_wired_integral :
    Continuous (fun p : Record i j × (↥D → Circle) =>
      ∫ a : Circle, angularDensity hij β D p.1 ((fun _ => a⁻¹) * p.2) ∂XY.uniform) := by
  have hc : Continuous (fun p : (Record i j × (↥D → Circle)) × Circle =>
      angularDensity hij β D p.1.1 ((fun _ => p.2⁻¹) * p.1.2)) :=
    ((continuous_angularDensity hij β D).comp (continuous_fst.comp continuous_fst)).eval
      (continuous_phase D continuous_snd.inv (continuous_snd.comp continuous_fst))
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun p : Record i j × (↥D → Circle) =>
      fun a : Circle => angularDensity hij β D p.1 ((fun _ => a⁻¹) * p.2))
    isCompact_univ hc.continuousOn (fun _ a _ ha => (ha (Set.mem_univ a)).elim))

def wiredDensity (U : Record i j) : C(↥D → Circle, ℝ) :=
  ⟨fun z => ∫ a : Circle, angularDensity hij β D U ((fun _ => a⁻¹) * z) ∂XY.uniform,
    continuous_curry U (continuous_wired_integral hij β D)⟩

theorem continuous_wiredDensity : Continuous (wiredDensity hij β D) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_wired_integral hij β D)

theorem wiredDensity_apply (U : Record i j) (z : ↥D → Circle) :
    wiredDensity hij β D U z =
      ∫ a : Circle, angularDensity hij β D U ((fun _ => a⁻¹) * z) ∂XY.uniform := rfl

theorem wiredDensity_pos (U : Record i j) (z : ↥D → Circle) : 0 < wiredDensity hij β D U z := by
  let p (a : Circle) := angularDensity hij β D U ((fun _ => a⁻¹) * z)
  have hc : Continuous p := (angularDensity hij β D U).continuous.comp
    (continuous_phase D continuous_id.inv (continuous_const (y := z)))
  have hp (a : Circle) : 0 < p a := angularDensity_pos hij β D U _
  change 0 < ∫ a, p a ∂XY.uniform
  rw [integral_pos_iff_support_of_nonneg (fun a => (hp a).le)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support p) (fun a => (hp a).ne'), measure_univ]
  exact zero_lt_one

theorem integral_wired_test (U : Record i j) (F : C(↥D → Circle, ℝ)) :
    (∫ z, F z * wiredDensity hij β D U z ∂XY.product (↥D)) =
      ∫ z, (∫ a : Circle, F ((fun _ => a) * z) ∂XY.uniform) *
        angularDensity hij β D U z ∂XY.product (↥D) := by
  let p := angularDensity hij β D U
  have hl : Continuous (fun q : (↥D → Circle) × Circle =>
      F q.1 * p ((fun _ => q.2⁻¹) * q.1)) :=
    (F.continuous.comp continuous_fst).mul (p.continuous.comp
      (continuous_phase D continuous_snd.inv continuous_fst))
  have hr : Continuous (fun q : (↥D → Circle) × Circle => F ((fun _ => q.2) * q.1) * p q.1) :=
    (F.continuous.comp (continuous_phase D continuous_snd continuous_fst)).mul
      (p.continuous.comp continuous_fst)
  simp only [wiredDensity_apply, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap (f := fun z a => F z * p ((fun _ => a⁻¹) * z))
      (hl.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_integral_swap (f := fun z a => F ((fun _ => a) * z) * p z)
      (hr.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  let g : ↥D → Circle := fun _ => a
  have he := integral_mul_left_eq_self (μ := XY.product (↥D)) (fun z => F z * p (g⁻¹ * z)) g
  simp only [inv_mul_cancel_left] at he
  exact he.symm

theorem integral_wiredDensity_one (U : Record i j) :
    (∫ z, wiredDensity hij β D U z ∂XY.product (↥D)) = 1 := by
  have he := integral_wired_test hij β D U (ContinuousMap.const _ 1)
  have ha := integral_angularDensity hij β D U (ContinuousMap.const _ 1)
  simp only [ContinuousMap.const_apply, one_mul, integral_const, probReal_univ, one_smul,
    alignedMean, angular_const] at he ha
  exact he.trans ha

private theorem sample_phase (a : Circle) (U : Record i j) (z : ↥D → Circle)
    (H : C(SpinConfiguration N, ℝ))
    (hH : ∀ σ τ, (∀ x ∈ D, σ x = τ x) → H σ = H τ) :
    H (turn hij a (Amplitude.updateSample hij (Amplitude.alignedExterior hij U)
      (Amplitude.inside D U) z)) = sampleTest hij D H U ((fun _ => a) * z) := by
  apply hH
  intro x hx
  change rotateSpin (planeRotation hij (-(a : ℂ).arg))
    (Amplitude.updateSample hij _ _ z x) = _
  simp only [Amplitude.updateSample, fillRegion, dite_eq_left hx, Charge.joined,
    Amplitude.inside, Pi.mul_apply, turn_spin]

theorem integral_wiredDensity (μ : ProbabilityMeasure (SpinConfiguration N))
    (H : C(SpinConfiguration N, ℝ))
    (hH : ∀ σ τ, (∀ x ∈ D, σ x = τ x) → H σ = H τ) :
    (∫ σ, H σ ∂(common hij (Amplitude.alignedUpdate hij β D μ)).toMeasure) =
      ∫ σ, (∫ z, sampleTest hij D H (pr i j σ) z * wiredDensity hij β D (pr i j σ) z
        ∂XY.product (↥D)) ∂μ.toMeasure := by
  have hc : Continuous (fun p : Circle × SpinConfiguration N => H (turn hij p.1 p.2)) :=
    H.continuous.comp (continuous_turn hij)
  let G : C(SpinConfiguration N, ℝ) := ⟨fun σ => ∫ a, H (turn hij a σ) ∂XY.uniform,
    continuousOn_univ.mp (continuousOn_integral_of_compact_support
      (f := fun σ a => H (turn hij a σ)) isCompact_univ (hc.comp continuous_swap).continuousOn
      (fun _ a _ ha => (ha (Set.mem_univ a)).elim))⟩
  rw [integral_common, integral_integral_swap
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine (Amplitude.integral_alignedUpdate hij β D μ G.continuous).trans ?_
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  let U := pr i j σ
  refine (alignedMean_sample hij β D U G.continuous).symm.trans ?_
  refine (integral_angularDensity hij β D U (sampleTest hij D G U)).symm.trans ?_
  refine Eq.trans ?_ (integral_wired_test hij β D U (sampleTest hij D H U)).symm
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact congrArg (· * angularDensity hij β D U z)
    (integral_congr_ae (ae_of_all _ fun a => sample_phase hij D a U z H hH))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
