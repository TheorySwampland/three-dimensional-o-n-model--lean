module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Sector

/-! Restrict just one coordinate of a bounded array. This lets
one homogeneous chart coexist with charts that have boundaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}

variable {M : ℕ} {b D γ L s r : ℝ} {d : Data E F}
    {P : AddSubgroup E} {Q : AddSubgroup F}


def atIndex (i : ι) (P : AddSubgroup E) : AddSubgroup (Sheet ι E) where
  carrier := {x | x i ∈ P}
  zero_mem' := P.zero_mem
  add_mem' := fun hx hy => P.add_mem hx hy
  neg_mem' := fun hx => P.neg_mem hx

theorem atIndex_closed (i : ι) (hP : IsClosed (P : Set E)) :
    IsClosed (atIndex i P : Set (Sheet ι E)) :=
  hP.preimage (get (fun _ : ι => E) i).continuous

theorem atIndex_sustains (i : ι) (hd : Sustains d P Q) :
    Sustains (indexed d ι) (atIndex i P) (atIndex i Q) where
  read j x := hd.read j (x i)
  insert j x := hd.insert j (x i)
  forward j x := hd.forward j (x i)
  back j x := hd.back j (x i)
  menu x := hd.menu (x i)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem atIndex_parallel {f : ι → ℝ → E → F} {t : ℝ}
    (i : ι) (h : ∀ x ∈ P, f i t x ∈ Q) :
    ∀ x ∈ atIndex i P, parallel f t x ∈ atIndex i Q := by
  intro x hx
  change parallel f t x i ∈ Q
  unfold parallel
  split
  · rename_i he
    rw [he.choose_spec i]
    exact h _ hx
  exact Q.zero_mem


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
