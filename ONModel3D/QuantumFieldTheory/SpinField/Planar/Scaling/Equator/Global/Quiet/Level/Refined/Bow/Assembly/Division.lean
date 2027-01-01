module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Promise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Branch
import Mathlib.Tactic.Linarith

/-! Geometry to be checked at a binary division. The short
comparisons at the centre only require a lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Clip (Region)
open Real Set

def piece (d : ℝ → ℝ) (v : ℝ) : Region := fun z => cap z (d z.1) v
def outside (d : ℝ → ℝ) (s t : ℝ) : Region := fun z => upper z (d z.1) s t
def inside (d : ℝ → ℝ) (s t : ℝ) : Region := fun z => lower z (d z.1) s t
def combine (d : ℝ → ℝ) (s t : ℝ) : Region := fun z => join z (d z.1) s t
def overlap (d : ℝ → ℝ) (s t : ℝ) : Region := fun z => cap z (d z.1) s ∩ cap z (d z.1) t

structure Division (β w l : ℝ) (d : ℝ → ℝ) (s b t : ℝ) : Prop where
  outer : Long β w l (outside d b t) (outside d s b)
  inner : Long β w l (inside d b t) (inside d s b)
  joined : Long β w l (combine d b t) (combine d s b)
  met : Long β w l (overlap d b t) (overlap d s b)
  left : Long β w l (piece d b) (piece d s)
  right : Long β w l (piece d t) (piece d b)
  both : Long β w l (piece d t) (piece d s) ∨ ∀ z, piece d t z = piece d s z
  plus : Narrow β w l (piece d b) (combine d s t)
  minus : Narrow β w l (overlap d s t) (piece d b)

variable {β w l s b t h : ℝ} {d : ℝ → ℝ} {k j i : ℕ}

theorem Division.center (v : Division β w l d s b t) :
    Promise β w l (fun F A => Bounds (8*A) (Clip.expense F (piece d b) (combine d s t))) := by
  have hb : Promise β w l (fun F A => Bounds A (Clip.expense F (piece d t) (piece d s))) := by
    rcases v.both with he|he
    · exact he.bound
    exact v.left.bound.mono fun _ _ hA _ => same he hA
  have hh := (v.plus.low.and v.minus.low).and ((v.joined.bound.and v.met.bound).and
    ((v.left.bound.and v.right.bound).and hb))
  refine hh.mono fun F A hA hm => ?_
  exact recover (A := piece d s) (B := piece d b) (D := piece d t) hA hm.1.1 hm.1.2
    hm.2.1.1 hm.2.1.2 hm.2.2.1.1 hm.2.2.1.2 hm.2.2.2

theorem branch
    (v : Division β w l (pitch h k) (mark j i) (mark (j+1) (2*i+1)) (mark j (i+1))) :
    Promise β w l (fun F A => Branch F h k j i (8*A)) := by
  refine ((v.outer.bound.and v.inner.bound).and (v.joined.bound.and v.center)).mono
    fun F A hA hh => ?_
  have hu : A ≤ 8*A := by linarith only [hA]
  exact ⟨(commute hh.1.1).weaken hu,(commute hh.1.2).weaken hu,
    (commute hh.2.1).weaken hu,hh.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
