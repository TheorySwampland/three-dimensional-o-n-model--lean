module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Update

/-! An inadmissible choice contributes zero to both readings.
Continue it with empty branches so that all terms have the same
terminal height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset Reference
open Acceleration.Register (Geometry title output lattice)
open Translation.Packet (Choice choices assemble attached packets Includes advance)
open Translation.Vacuum (available distant)
open Shield.Frontier.Letter (Mesh Register)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z : ℝ}
    {S P D V T : Finset (Finset Site)} {M : Finset Site}
    {R : Register Site} {v : ℕ → ℝ}

theorem zero {J : Mesh Site} (hJ : J.Capacity L) (hb : 0 ≤ B)
    (hv : ∀ i, 0 ≤ v i) (hj : j ≤ n) : Layer B L n v j R 0 0 := by
  induction hj using Nat.decreasingInduction generalizing R with
  | self => exact .done (abs_zero.trans_le hb)
  | of_succ j h ih =>
    refine step (S := (∅ : Finset Unit)) (U := fun _ => ∅) (Y := fun _ => ∅)
      (w := fun _ => 0) (m := fun _ => 0) (f := fun _ => 0) (g := fun _ => 0)
      h hJ (fun _ => le_rfl) (by simp) (by simp) (fun _ => by simpa using hv j) ?_ ?_
    · simp [total]
    · intro V _ _
      simp only [rest,total,mul_zero,sum_const_zero]
      exact ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
