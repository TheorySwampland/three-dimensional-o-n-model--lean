module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Second
public import Mathlib.MeasureTheory.Measure.GiryMonad
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! Measurability of the genuine conditional priors in both the
pinned spins and the output of the bottom table. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open Stress.Fixed.Construction.Posterior
variable {I E K L R : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Fintype K] [Fintype L] [Fintype R]
namespace Channel
variable (A : Channel I K) (B : Channel I L) (C : Channel I R)
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2) (y : K → ℝ)

open scoped ENNReal

/-- Kernel formula for the hidden state after both kinds of readings. -/
theorem law_kernel :
    (A.law g S ξ y).toMeasure = (LeeYang.prior I 2).withDensity
      (fun η => ENNReal.ofReal ((A.tilt g S ξ y).weight 1 η / A.evidence g S (ξ,y))) := by
  let w (η : I → Spin 2) := density g 1 (splice S η ξ) / fixedVacuum g S ξ 1
  let b := Heat.density (hidden g S ξ).toMeasure (A.input S ξ) 1 y
  let f (η : I → Spin 2) := Heat.pdf 1 (A.input S ξ η) y / b
  have hw : Measurable w :=
    ((density_one g).measurable.comp ((continuous_splice S).measurable.comp
      (measurable_id.prodMk measurable_const))).div_const _
  have hf : Measurable f := (Heat.measurable_pdf_left (A.input_cont S ξ).measurable 1 y).div_const b
  change ((LeeYang.prior I 2).withDensity (fun η => ENNReal.ofReal (w η))).withDensity
    (fun η => ENNReal.ofReal (f η)) = _
  rw [← withDensity_mul _ hw.ennreal_ofReal hf.ennreal_ofReal]
  congr 1
  funext η
  have hp := fixed_pos g S ξ 1
  have hq := (A.tilt g S ξ y).mass_pos 1
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_pos (density_pos _ _ _) hp).le,
    A.weight_one, evidence]
  congr 1
  unfold f b
  rw [A.density_eq,input]
  field_simp

abbrev Data (I K : Type) := (I → Spin 2) × (K → ℝ)

def family (p : Data I K) := A.law g S p.1 p.2

def test (S : Finset I) (p : Data I K) (j : L) : (I → Spin 2) → ℝ :=
  B.scalar S p.1 j

theorem measurable_family : Measurable (fun p => (A.family g S p).toMeasure) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [family,A.law_kernel,withDensity_apply _ hs]
  have hv : Measurable (fun p : Data I K × (I → Spin 2) =>
      (A.tilt g S p.1.1 p.1.2).weight 1 p.2) := by
    have hu := (A.joint_cont g S).measurable.comp (show Measurable
      (fun p : Data I K × (I → Spin 2) => (p.1.1,p.1.2,(1:I → ℝ),p.2)) by fun_prop)
    simpa only [Function.comp_def,tilt] using hu
  have hm := (A.evidence_continuous g S).measurable.comp
    (measurable_fst : Measurable (Prod.fst : Data I K × (I → Spin 2) → Data I K))
  exact (hv.div hm).ennreal_ofReal.lintegral_prod_right'

omit [Fintype K] in
theorem measurable_test (j : L) : Measurable
    (fun q : Data I K × (I → Spin 2) => B.test S q.1 j q.2) := by
  have hs : Measurable (fun q : Data I K × (I → Spin 2) => splice S q.2 q.1.1) :=
    (continuous_splice S).measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  exact (measurable_pi_apply j).comp (B.signal_cont.measurable.comp hs)

omit [Fintype I] [Fintype K] in
theorem test_bounded :
    ∃ M : ℝ, ∀ (p : Data I K) j η, |B.test S p j η| ≤ M := by
  refine ⟨∑ j, |B.amp j|, fun p j η => ?_⟩
  rw [test,scalar,input,signal,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (coord_bound ..)).trans
    (Finset.single_le_sum (f := fun j => |B.amp j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
