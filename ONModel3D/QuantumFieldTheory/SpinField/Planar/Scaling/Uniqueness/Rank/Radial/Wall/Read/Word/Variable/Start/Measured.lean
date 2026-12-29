module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Variable.Advance

import Mathlib.Tactic.NormNum

/-! Recovery from the measured two-copy experiment. The initial
dipole record is made at exponent 45/16 and compared to the intrinsic
heat at exponent 23/8. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Filter
open NonGaussian (betaChi)
open Thermal.Bond (State Recovers)
open Equator.Rigid (Measured)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest}

theorem recovers (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) : Recovers ν hS f := by
  have hρ : 0 < (45/16:ℝ) := by norm_num
  have hr : (45/16:ℝ) < 3 := by norm_num
  apply recovers_of_records hν hS hf hw (ρ := 45/16) (ρ' := 23/8)
    (by norm_num) (by norm_num) (by norm_num)
  · intro u t Q h p hk ht hT hroom K M γ hK hM ha hγ hγ'
    exact Unit.variable_advance (r := t) (t := t) hν hS hf hw h hk hρ hr hK hM (hT.mono_left hk) hroom ht
      ((hT.eventually (eventually_ge_atTop 8)).filter_mono hk) (.of_forall fun _ => le_rfl) ha hγ hγ'
  · intro u r Q h p hk s hs h₈ hsr hT hroom K hK ha g
    exact Unit.variable_measured (r := r) (t := fun _ => s) hν hS hf hw h hk hρ hr hK (by positivity) hT hroom
      (fun _ => hs) (.of_forall fun _ => h₈) (.of_forall hsr) ha g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
