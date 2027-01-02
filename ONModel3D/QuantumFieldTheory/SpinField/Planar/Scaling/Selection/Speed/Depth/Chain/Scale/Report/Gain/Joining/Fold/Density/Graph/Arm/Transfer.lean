module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Transfer

/-! An actual mark acts by the step of the measured system. Use the
local Gram matrix on that mark, before changing any time or unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark TreeJet Finset
open Critical (Spacing)
open Reconcile
open WordJet (Direction)
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] [DecidableEq κ]

structure Realized (b : Book κ) (S : Relay.System Ω κ) (V : Leg → Ω → Direction)
    (q : Sphere) (i : ℕ) : Prop where
  front : ∀ a, place V (b.front Direction q a) = S.inside i a
  rear : ∀ a, place V (b.rear Direction q a) = S.outside i a
  inverse : ∀ a c, Dynamic.dual b (reader S.law V) q a c = S.inverse i a c

variable {b : Book κ} {S : Relay.System Ω κ} {V : Leg → Ω → Direction}
    {q : Sphere} {i n : ℕ} {B : Spacing}

local notation "L" => reader S.law V
local notation "G" => Dynamic.dual b L

theorem Realized.step (h : Realized b S V q i) (X : Space Direction) :
    place V (Dynamic.erase b L G q X) = S.step i (place V X) := by
  rw [Dynamic.erase,S.step_apply,map_sub,map_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun a _ => ?_)
  rw [map_smul,h.front,S.gain_apply]
  refine congrArg (· • S.inside i a) (sum_congr rfl fun c _ => ?_)
  rw [h.inverse,reader_apply,map_mul,h.rear]

theorem transfer (h : ∀ j < n, Realized b S V (Book.sphere B q j) (i+j))
    (X : Space Direction) :
    place V (Dynamic.packet b L G B q X n) = S.transfer i (i+n) (place V X) := by
  induction n with
  | zero => rw [Dynamic.packet,Nat.add_zero,S.transfer_empty le_rfl,LinearMap.id_apply]
  | succ n ih =>
    rw [Dynamic.packet,(h n (Nat.lt_succ_self n)).step,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),Nat.add_succ,S.transfer_step (Nat.le_add_right i n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
