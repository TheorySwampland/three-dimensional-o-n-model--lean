module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Child
import Mathlib.Tactic.Ring

/-! The same set of independently chosen positions occurs in the physical transfer and in the retained reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open scoped Classical
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)

variable {m j N : ℕ} {r u δ H C K : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading}
    {J : Finset SlotIndex → ℂ} {L : Finset SlotIndex}

open Translation.Reversal (mask)
open Translation.Reversal.Direct (descend child)

theorem move (g : Geometry m H r u δ)
    (h : Fair.Matches H U t J j M L b) (hl : Valid H U j L)
    (hv : v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)))
    (ha : v.1 ⊆ outside H (U (j+1)) M)
    (hm : Moves m H U J j L v M) :
    Fair.Matches H U t J (j+1) (parent m M v) (append L j v.1)
      (descend m H U t j (outside H (U (j+1)) M) b v) := by
  intro T hT
  have hp := (mem_packets.mp (Fair.branch_packet hv)).2
  have hr := Translation.Reversal.Average.restore_pass
    (S := labels H U (j+1)) (P := labels H U (j+2)) (v₀ := v)
    (M := M.image (index 0 m)) (t := t) (b := mask (outside H (U (j+1)) M) b) g hp hT
  rw [hm T hT,hl.degree_append,pow_add]
  unfold descend child
  rw [mul_assoc (t^degree L * t^size v.1),mul_assoc (t^degree L)]
  change _ = t^degree L * (t^size v.1 * restore t _ T)
  rw [hr,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have hc := allowed g hv ha hT c
  rw [h _ hc,restore,mask,ite_eq_left (mem_packets.mp hc).1,Complex.real_smul,Complex.real_smul]
  ring

theorem excluded {D : Finset (Finset Site)} (h : ¬ v.1 ⊆ D) :
    descend m H U t j D b v = 0 := by
  funext T
  unfold descend child Translation.Reversal.Average.pass
  refine sum_eq_zero fun c _ => ?_
  rw [mask,ite_eq_right (fun hh => h (subset_union_left.trans hh)),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
