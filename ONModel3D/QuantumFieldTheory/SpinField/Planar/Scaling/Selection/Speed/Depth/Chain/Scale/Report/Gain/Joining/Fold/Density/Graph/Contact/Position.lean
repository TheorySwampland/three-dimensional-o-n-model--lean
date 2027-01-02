module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Wall

/-! Each descent keeps the center fixed. The scale factor in the next shell is read at its own radius, without imposing a power law on these factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

theorem sink_zero (g : Sphere) : F.sink 0 g = g := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.ratio.val^(-(↑(0:ℕ):ℤ)) * g.2.val = _
  simp

theorem sink_add (g : Sphere) (a n : ℕ) : F.sink n (F.sink a g) = F.sink (a+n) g := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.ratio.val^(-(n:ℤ)) * (F.ratio.val^(-(a:ℤ)) * g.2.val) =
    F.ratio.val^(-(↑(a+n:ℕ):ℤ)) * g.2.val
  rw [← mul_assoc,← zpow_add₀ F.ratio.property.ne',Nat.cast_add,neg_add_rev]

def factor (q : Sphere → J) (g : Sphere) : ℕ → J
  | 0 => 1
  | n+1 => factor q g n * q (F.sink n g)

omit [Algebra ℝ J] in
theorem factor_first (q : Sphere → J) (g : Sphere) (n : ℕ) :
    factor F q g (n+1) = q g * factor F q (F.sink 1 g) n := by
  induction n with
  | zero => rw [factor,factor,factor,sink_zero,one_mul,mul_one]
  | succ n ih =>
    rw [factor,ih,show factor F q (F.sink 1 g) (n+1) =
      factor F q (F.sink 1 g) n * q (F.sink n (F.sink 1 g)) from rfl,
      sink_add,Nat.add_comm 1,mul_assoc]

omit [Algebra ℝ J] in
theorem factor_ratio (q p : Sphere → J)
    (h : ∀ g, q g * p (F.sink 1 g) = p g) (g : Sphere) (n : ℕ) :
    factor F q g n * p (F.sink n g) = p g := by
  induction n generalizing g with
  | zero => rw [factor,one_mul,sink_zero]
  | succ n ih =>
    rw [factor_first,mul_assoc,← Nat.add_comm 1 n,← sink_add,ih,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
