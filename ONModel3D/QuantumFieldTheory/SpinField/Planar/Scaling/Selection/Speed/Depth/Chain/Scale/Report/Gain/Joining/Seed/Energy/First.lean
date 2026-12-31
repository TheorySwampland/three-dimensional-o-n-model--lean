module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Observe
import Mathlib.Tactic.Linarith

/-! Bound the first observable including its deterministic log weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Finset
open Recovery.Layer.Band.Tree (combine child)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
variable {A Y : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Y] {m R L k ℓ : ℕ} {v : Site} {e : Experiment (Word A m) Y}
    (b : Tilt.Field e v R R L) {X : ℝ}

theorem abs_factor (hw : ∀ a, Real.exp (b.W 0 a) ∈ Set.Icc (1/2:ℝ) (3/2)) (ω : Y) :
    ‖factor b ω‖ ≤ 1 := by
  let x := factor b ω
  have h : Real.exp x ∈ Set.Icc (1/2:ℝ) (3/2) := hw _
  have h' : Real.exp (-x) ≤ 2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
    linarith [h.1]
  rw [Real.norm_eq_abs,abs_le]
  change -1 ≤ x ∧ x ≤ 1
  constructor
  · linarith only [h',Real.add_one_le_exp (-x)]
  · linarith only [h.2,Real.add_one_le_exp x]

theorem first (hk : 1 ≤ k) (hr : b.Realizes 0 ℓ)
    (hw : ∀ a, Real.exp (b.W 0 a) ∈ Set.Icc (1/2:ℝ) (3/2))
    (hf : ∀ a ∈ box m, lpNorm (term b.ν b.P a ℓ) k b.joint.toMeasure ≤ X) :
    lpNorm (e.energy v (3*ℓ)) k e.μ.toMeasure ≤ 1 + (box m).card * X := by
  have hm : Measurable (factor b) :=
    fun s _ => (e.shown v R).known ((fun q => b.W 0 (Carrier.extend q 0)) ⁻¹' s)
  have ht : MemLp (factor b) k e.μ.toMeasure :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall (abs_factor b hw))
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (observe b hr),toReal_eLpNorm]
  refine (lpNorm_add_le ht (by exact_mod_cast hk)).trans (add_le_add ?_ ?_)
  · refine (lpNorm_mono_real (memLp_const (1:ℝ)) (abs_factor b hw)).trans ?_
    rw [lpNorm_const' (by positivity) (by simp)]
    simp
  exact aggregate b hk (fun a => term b.ν b.P a.val ℓ)
    (fun a => term_mem b.reported a.val ℓ k) (fun a => hf a.val a.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
