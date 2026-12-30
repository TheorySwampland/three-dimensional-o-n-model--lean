module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Cone

/-! The two possible starting records in a dependence calculation.
Close to the center only the first report is needed. Farther away
the unchanged part of the report and the shared data suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Reflect (slice)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}

variable [Nonempty V] {y z' : Word V (8*R)}

theorem slice_entry (h : slice i a y = slice i a z') {j : Site}
    (hj : j ∈ Trace.window a i) : Carrier.extend y j = Carrier.extend z' j := by
  have he := congrFun h ⟨-i+j,Trace.window_iff.mp hj⟩
  change Carrier.extend y (i+(-i+j)) = Carrier.extend z' (i+(-i+j)) at he
  rwa [add_neg_cancel_left] at he

theorem slice_eq (h : ∀ j ∈ Trace.window a i, Carrier.extend y j = Carrier.extend z' j) :
    slice i a y = slice i a z' := by
  funext j
  apply h (i+j.val)
  rw [Trace.window_iff,neg_add_cancel_left]
  exact j.property

omit [Nonempty V] in
theorem exterior {j : Site} (hi : i ∉ box (2*R+2*a)) (hj : j ∈ Trace.window a i) :
    j ∉ box (2*R) :=
  fun he => hi (reach (reverse_window hj) he (by omega))

theorem matches_slice (hi : i ∉ box (2*R+2*a)) (ha : d ≤ a) (hm : Trial.Matches y z') :
    slice i d y = slice i d z' :=
  slice_eq fun j hj => hm j (exterior hi (wider hj ha))

namespace Schedule

theorem nearby (h : Schedule W p l t H f r) (ha : 10*a ≤ R) (ho : H*l ≤ a)
    (hi : i ∈ box (2*R+2*a)) :
    Guard r W i a (fun b c => slice i a b.1 = slice i a c.1) := by
  constructor
  · intro x z he k hk
    have he' := slice_entry (y := W.top x) (z' := W.top z) he hk
    rw [Carrier.extend,Carrier.extend,dite_eq_left k.property,dite_eq_left k.property] at he'
    exact he'
  intro _ _ _ e hs he
  exact (h.free (e := e) (reach he hi (c := 2*R+3*a) (by omega)) (by omega) hs).elim

theorem distant (r : Sequence s R n) (W : Tape Ω Θ U V C E s m R)
    (hi : i ∉ box (2*R+2*a)) :
    Guard r W i a (fun b c => Trial.Matches b.1 c.1 ∧ b.2 = c.2) := by
  constructor
  · intro x z he k hk
    have h := he.1 _ (exterior hi hk)
    rw [Carrier.extend,Carrier.extend,dite_eq_left k.property,dite_eq_left k.property] at h
    exact h
  exact fun _ _ he e hs _ => (r.fixed_eq.mp he.2).2 e hs

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
