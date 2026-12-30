module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Prefix

/-! An exterior disclosure retains every local predecessor.
The log rate of each shared disclosure is consequently the same
on the two records. -/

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
open Trial (Matches)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}

variable [Nonempty V]

structure Coupled (r : Sequence s R n) (W : Tape Ω Θ U V C E s m R) (x z : Ω) : Prop where
  outer : Matches (W.top x) (W.top z)
  fixed : r.fixed W x = r.fixed W z

theorem Coupled.extra (h : Coupled r W x z) : W.extra x = W.extra z :=
  (r.fixed_eq.mp h.fixed).1

theorem Coupled.value (h : Coupled r W x z) (he : r.shared e) : W.value e x = W.value e z :=
  (r.fixed_eq.mp h.fixed).2 _ he

theorem Coupled.letter (h : Coupled r W x z) (i : Cell R) (hi : i.val ∉ box (2*R)) :
    W.top x i = W.top z i := by
  have he := h.outer _ hi
  rw [Carrier.extend,Carrier.extend,dite_eq_left i.property,dite_eq_left i.property] at he
  exact he

namespace Schedule

variable (h : Schedule W p l t H f r)

include h

omit [Nonempty V] in
theorem shared_of_far (e : Task s R) (he : e.2.val ∉ box (3*R)) : r.shared e := by
  intro j hj
  subst e
  exact (he (h.center j)).elim

omit [Nonempty V] in
theorem shared_before (he : r.shared e) {u : Task s R}
    (hk : u.2.val ∈ Trace.window l e.2.val) (hu : W.past p t e u) : r.shared u := by
  intro j hj
  subst u
  obtain ⟨b,hb,hb'⟩ := h.active j
  have ht := h.room (h.before e (r.task j) hk hu)
  have hy : Active H l f e := ⟨l+b,reach (reverse_window hk) hb le_rfl,by omega⟩
  obtain ⟨k,hk⟩ := (h.appears e).mp hy
  exact (Nat.not_lt_zero _ (he k hk)).elim

theorem shared_cell (hw : W.Complete) (hz : Coupled r W x z)
    (k : Cell R) (hk : k.val ∉ box (3*R)) : W.cell k x = W.cell k z :=
  hw.recover _ _ (hz.letter k (fun he => hk (box_subset (by omega) he)))
    fun j => hz.value (h.shared_of_far (j,k) hk)

theorem shared_key (hr : H*l+l ≤ R) (hz : Coupled r W x z) (he : r.shared e) :
    W.key p l t e x = W.key p l t e z := by
  refine Tape.key_eq.mpr fun k hk => Tape.known_iff.mpr ⟨hz.letter k ?_,?_⟩
  · intro hk'
    exact h.free (e := e) (reach (reverse_window hk) hk' (c := l+2*R) le_rfl) (by omega) he
  exact fun j hj => hz.value (h.shared_before he (u := (j,k)) hk hj)

theorem shared_rate [Fintype Ω] [Fintype Θ] (J : Joint Ω Θ U V R' R)
    (hr : H*l+l ≤ R) (hz : Coupled r W x z) (he : r.shared e) :
    W.rate J p l t e x = W.rate J p l t e z := by
  rw [Tape.rate,Tape.rate,h.shared_key hr hz he,hz.value he]

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
