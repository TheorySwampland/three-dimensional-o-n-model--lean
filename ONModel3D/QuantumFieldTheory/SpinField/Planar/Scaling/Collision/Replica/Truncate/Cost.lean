module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Different
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Extra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Flip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Marked

/-! Every truncation term has two marked arrows. The remaining positive
graph is a double, a star or two independent doubles. No truncation is
made in the other field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge
open Collision.Group (mix SummableAt)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (v w : I → ℝ)

def opposite : Table I :=
  pairs w (fun i j => cutP g v i (cutN g v j (fun p n s t =>
    counted g (v+w) p n (s + Pi.single j 1) (t + Pi.single i 1))))

def repeated : Table I :=
  pairs w (fun i j => cutN g v i (cutN g v j (fun p n s t =>
    counted g (v+w) p n (s + Pi.single i 1 + Pi.single j 1) t)))

def separated : Table I :=
  pairs w (fun i j p n s t => counted g w (Pi.single j 1) 0 (Pi.single i 1) 0 *
    counted g v (p + Pi.single i 1) n (s + Pi.single j 1) t)

variable (hv : 0 ≤ v) (hw : 0 ≤ w)

def flipped (hv : 0 ≤ v) (hw : 0 ≤ w) : Table I :=
  pairs w (fun i j => cutP g v i (cutN g v j (fun p n s t =>
    Star.reading g v w hv hw p n s t (Pi.single j 1) (Pi.single i 1))))

def marked (hv : 0 ≤ v) (hw : 0 ≤ w) : Table I :=
  pairs w (fun i j p n s t => cutP g v j (fun a b c d =>
    Star.reading g v w hv hw a b c d 0 (Pi.single j 1)) (p + Pi.single i 1) n (s + Pi.single i 1) t)

def cost (hv : 0 ≤ v) (hw : 0 ≤ w) : Table I :=
  opposite g v w + repeated g v w + flipped g v w hv hw + marked g v w hv hw + separated g v w

theorem summable_cost (p n s t : I → ℕ) : SummableAt w (Group.Pair.cost g p n s t) :=
  (((summable_extra g w p n s t).add (summable_flip g w p n s t)).add
    (summable_marked g w p n s t)).add (summable_different g w p n s t)

private theorem cost_eq : (fun p n s t => mix w (Group.Pair.cost g p n s t)) =
      (fun p n s t => mix w (Group.Pair.extra g p n s t)) +
      (fun p n s t => mix w (Group.Pair.flip g p n s t)) +
      (fun p n s t => mix w (Group.Pair.marked g p n s t)) +
      (fun p n s t => mix w (Group.Pair.different g p n s t)) := by
    funext p n s t
    have ha := summable_extra g w p n s t
    have hb := summable_flip g w p n s t
    have hc := summable_marked g w p n s t
    have hd := summable_different g w p n s t
    simp only [Pi.add_apply]
    rw [← Group.mix_add ha hb, ← Group.mix_add (ha.add hb) hc,
      ← Group.mix_add ((ha.add hb).add hc) hd]
    rfl

private theorem transfer_extra :
    Transfer v (fun p n s t => mix w (Group.Pair.extra g p n s t))
      (opposite g v w + repeated g v w) := by
  rw [mix_extra, opposite, repeated]
  refine Transfer.add (Transfer.pairs w fun i j => ?_) (Transfer.pairs w fun i j => ?_)
  · have h := (transfer_counted g v w).shift 0 0 (Pi.single j 1) (Pi.single i 1)
    simp only [add_zero] at h
    exact (h.cutN g j).cutP g i
  · have h := (transfer_counted g v w).shift 0 0 (Pi.single i 1 + Pi.single j 1) 0
    simp only [add_zero, ← add_assoc] at h
    exact (h.cutN g j).cutN g i

private theorem transfer_flip :
    Transfer v (fun p n s t => mix w (Group.Pair.flip g p n s t)) (flipped g v w hv hw) := by
  rw [mix_flip, flipped]
  exact Transfer.pairs w fun i j =>
    ((transfer_leaf g v w hv hw (Pi.single j 1) (Pi.single i 1)).cutN g j).cutP g i

private theorem transfer_marked :
    Transfer v (fun p n s t => mix w (Group.Pair.marked g p n s t)) (marked g v w hv hw) := by
  rw [mix_marked, marked]
  refine Transfer.pairs w fun i j => ?_
  simpa only [add_zero] using ((transfer_leaf g v w hv hw 0 (Pi.single j 1)).cutP g j).shift
    (Pi.single i 1) 0 (Pi.single i 1) 0

private theorem transfer_different :
    Transfer v (fun p n s t => mix w (Group.Pair.different g p n s t)) (separated g v w) := by
  rw [mix_different, separated]
  refine Transfer.pairs w fun i j => ?_
  simpa only [add_zero] using ((transfer_bare g v).shift (Pi.single i 1) 0 (Pi.single j 1) 0).mul
    (counted g w (Pi.single j 1) 0 (Pi.single i 1) 0)

theorem transfer_cost :
    Transfer v (fun p n s t => mix w (Group.Pair.cost g p n s t)) (cost g v w hv hw) := by
  rw [cost_eq, cost]
  exact (((transfer_extra g v w).add (transfer_flip g v w hv hw)).add
    (transfer_marked g v w hv hw)).add (transfer_different g v w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
end
