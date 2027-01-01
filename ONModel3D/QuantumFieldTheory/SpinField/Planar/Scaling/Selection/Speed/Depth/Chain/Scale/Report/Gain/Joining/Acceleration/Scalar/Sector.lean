module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Indexed

/-! A symmetry condition on each real coordinate is closed
on the bounded array, and holds after every nonlinear step. -/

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


def every (ι : Type) (P : AddSubgroup E) : AddSubgroup (Sheet ι E) where
  carrier := {x | ∀ i, x i ∈ P}
  zero_mem' := fun _ => P.zero_mem
  add_mem' := fun hx hy i => P.add_mem (hx i) (hy i)
  neg_mem' := fun hx i => P.neg_mem (hx i)

theorem every_closed (ι : Type) (hP : IsClosed (P : Set E)) :
    IsClosed (every ι P : Set (Sheet ι E)) := by
  change IsClosed {x : Sheet ι E | ∀ i, x i ∈ P}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => hP.preimage (get (fun _ : ι => E) i).continuous

theorem every_sustains (ι : Type) (hd : Sustains d P Q) :
    Sustains (indexed d ι) (every ι P) (every ι Q) where
  read j _ hx i := hd.read j _ (hx i)
  insert j _ hx i := hd.insert j _ (hx i)
  forward j _ hx i := hd.forward j _ (hx i)
  back j _ hx i := hd.back j _ (hx i)
  menu _ hx i := hd.menu _ (hx i)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem every_parallel {f : ι → ℝ → E → F} {t : ℝ}
    (h : ∀ i, ∀ x ∈ P, f i t x ∈ Q) :
    ∀ x ∈ every ι P, parallel f t x ∈ every ι Q :=
  fun x hx i => parallel_mem f Q t x (fun j => h j _ (hx j)) i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
