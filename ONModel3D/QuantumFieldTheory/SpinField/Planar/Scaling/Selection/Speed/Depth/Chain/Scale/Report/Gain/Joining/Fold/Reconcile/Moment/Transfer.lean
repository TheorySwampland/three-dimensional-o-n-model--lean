module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Moment.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Transfer

/-! Identify the entire projected transfer, with the lower endpoint one level below its first cut. Each subtraction creates a linear combination of single templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Moment

open Network Network.Flow Network.Flow.Mark TreeJet Finset
open WordJet (Direction)
open Critical (Spacing)
open scoped Classical

variable {Ω : Type} {ok : Leg → Prop} {V : Leg → Ω → Direction} {P : ℕ}
    {x y : Space Direction} {f g : Ω → Direction}
    {L : Space Direction →ₗ[Direction] Direction}

variable [Fintype Ω] {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : Relay.System Ω κ} {b : Book κ} {i n : ℕ} {q : Sphere} {B : Spacing}

theorem transfer (h : Exact ok V (P+P) S.law L) (hx : Matches ok V P x f)
    (hw : ∀ j < n, Wall ok V P b S (Book.sphere B q j) (i+j)) :
    Matches ok V P (Dynamic.packet b L (Dynamic.dual b L) B q x n)
      (S.transfer i (i+n) f) := by
  induction n with
  | zero =>
    rw [Dynamic.packet,Nat.add_zero,S.transfer_empty le_rfl,LinearMap.id_apply]
    exact hx
  | succ n ih =>
    rw [Dynamic.packet,Nat.add_succ,S.transfer_step (Nat.le_add_right i n)]
    exact (hw n (Nat.lt_succ_self _)).erase h
      (ih fun j hj => hw j (Nat.lt_succ_of_lt hj))

theorem close (h : Exact ok V (P+P) S.law L)
    (hx : Matches ok V P x f) (hy : Matches ok V P y g)
    (hw : ∀ j < n, Wall ok V P b S (Book.sphere B q j) (i+j)) :
    L (x*Dynamic.packet b L (Dynamic.dual b L) B q y n) =
      S.law.law (f*S.transfer i (i+n) g) :=
  h.pair hx (transfer h hy hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Moment
end
