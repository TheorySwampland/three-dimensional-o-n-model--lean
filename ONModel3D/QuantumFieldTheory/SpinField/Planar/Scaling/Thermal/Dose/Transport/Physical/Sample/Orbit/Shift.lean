module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Stable
import Mathlib.Tactic.Ring

/-! Changing the distance of the exterior insertion by a fixed
positive factor has no effect on an annular characteristic function
in the outer limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

open Thermal.Exclusion.Detection.Positive.Cross
open Thermal.Exclusion.Detection.Mixing (averaged)
open Thermal.Exclusion.Delete.Exterior (limits)
open Thermal.Exclusion.Wall.Separation.Distance (Uniform)
open Thermal.Dose.Uniform (phase)

variable (h : Realizes ν S p u M) (hS : IsRawField S)
    {U : Ultrafilter ℕ} {Q : ℝ × ℕ × ℕ → Pair}

local notation "proj" => (fun z : ℝ × ℕ × ℕ => id (Prod.snd (Prod.snd z)))
local notation "L" => (limits (U : Filter ℕ) (atTop : Filter ℕ))
local notation "Z" => (fun z => averaged (Q z))

include hS in
theorem shift (hu : (U : Filter ℕ) ≤ atTop)
    (hQ : Uniform (U : Filter ℕ) atTop u Z) (ht : 0 < t) (g : Annulus t)
    {s : ℝ → ℝ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun z : ℝ × ℕ × ℕ => Thermal.Dose.Uniform.phase h proj Z g.val z -
      Thermal.Dose.Uniform.phase h proj Z g.val (s z.1,z.2)) L (𝓝 0) := by
  refine Phase.complex_zero fun e => ?_
  have hf := Phase.component_test h (j := id) (tendsto_id.mono_left hu) ht e g
  have hc : Phase.Test (U : Filter ℕ) u 1 (fun _ => 1) :=
    .of_forall fun _ => ⟨measurable_const,fun _ _ _ => rfl,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have h₁ := Phase.moving hQ (by positivity : 0 < t*3) hf hs
  have h₂ := Phase.moving hQ one_pos hc hs
  have hv := (h₁.const_mul 2).sub h₂
  rw [mul_zero,sub_zero] at hv
  refine hv.congr fun z => ?_
  rw [map_sub,Phase.part_value h (j := id) hS Q g z e,Phase.part_value h (j := id) hS Q g (s z.1,z.2) e]
  simp only [Phase.value,ContinuousMap.one_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
