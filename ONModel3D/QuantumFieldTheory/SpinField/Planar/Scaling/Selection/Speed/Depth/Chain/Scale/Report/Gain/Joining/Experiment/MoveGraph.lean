module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.MoveWord

/-! The turn of a complete product is represented by turning each input and center. All mixed exterior tests agree, so no symmetry of the slot enumeration is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Selection.Network.Flow.Slot (Local Mass Room point)
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Recovery.Full (polarity_local)
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Selection.Letter.Period.Magnetic.Placement (Layout)
open Calibration.Gap.Physical (located located_iff)
open Calibration.Symmetry
open Calibration.Symmetry.Cube (item turn push push_point Same probe)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k : ℕ}
    {L T : Selection.Letter.Period.Magnetic.Placement.Layout F u u k} {g : Group3}

open Selection.Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Selection.Letter.Period.Magnetic.Initial (product_tested Separate Tested)
open Function

variable {h : Room F u η γ} {o : F.Tables}
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include hi

theorem Moves.readings (hm : Moves L T g) (Y : Fin k → Mass F u) :
    Same h o (push g (L.product η h.fit.one h.upper Y))
      (T.product η h.fit.one h.upper (fun i => push g (Y i))) := by
  intro O hO
  obtain ⟨t,ht⟩ := (show Initial.Tested (probe h o O) from ⟨_,fun _ => rfl⟩)
  let f := fun X => probe h o O (push g (L.product η h.fit.one h.upper X))
  let z := fun X : Fin k → Mass F u =>
    probe h o O (T.product η h.fit.one h.upper (fun i => push g (X i)))
  have hf : Separate f := by
    intro X i
    simp only [f,ht,Cube.eval_push]
    exact product_tested _ _ _ _ X i _
  have hz : Separate z := by
    intro X i
    let W := fun j => push g (X j)
    have he (v : Mass F u) : (fun j => push g (update X i v j)) =
        update W i (push g v) := by
      funext j
      by_cases hj : j = i <;> simp [W,hj]
    simp only [z,he,ht]
    exact Cube.tested_push g (product_tested T η h.fit.one h.upper W i t)
  exact separate_eq η hf hz (hm.atoms h (Cube.permutes h o hO hi)) Y

theorem reindexed {n : ℕ} (S : Selection.Letter.Period.Magnetic.Placement.Layout F u u n) (T : Selection.Letter.Period.Magnetic.Placement.Layout F u u k)
    (e : Fin k ≃ Fin n) (hc : ∀ i, S.center (e i) = T.center i)
    (hs : ∀ i, S.scale (e i) = T.scale i) (Y : Fin n → Mass F u) :
    Same h o (S.product η h.fit.one h.upper Y) (T.product η h.fit.one h.upper (Y ∘ e)) := by
  intro O hO
  exact Cube.padded h o hO hi e.injective S T hc hs Y
    (fun i h => (h (e.surjective i)).elim)

omit hi
open Selection.Letter.Period.Magnetic.Recovery.Full (Open socket)

def Equivalent (h : Room F u η γ) (o : F.Tables) (x y : Mass F u) : Prop :=
  ∀ O : Flow.Family, Mark.Book.Remote F O → probe h o O x = probe h o O y

include hi

theorem exchange_slot {x y : Mass F u} (he : Equivalent h o x y)
    {i : Fin k} (hc : Open L i) (V : Fin k → Mass F u) :
    Same h o (L.product η h.fit.one h.upper (update V i x))
      (L.product η h.fit.one h.upper (update V i y)) := by
  intro O hO
  refine Initial.Place.mixed η i x y (Cube.separate h o L O) (Cube.separate h o L O)
    (fun w => ?_) V
  rw [Cube.one_slot h o hO hi L i w,Cube.one_slot h o hO hi L i w]
  exact he _ (Cube.socket_remote L w i h.fit.one hO hc)

theorem exchange {V W : Fin k → Mass F u} (hc : ∀ i, Open L i)
    (he : ∀ i, Equivalent h o (V i) (W i)) :
    Same h o (L.product η h.fit.one h.upper V) (L.product η h.fit.one h.upper W) := by
  let A (S : Finset (Fin k)) := fun i => if i ∈ S then W i else V i
  have hs (S : Finset (Fin k)) : Same h o (L.product η h.fit.one h.upper V)
      (L.product η h.fit.one h.upper (A S)) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show A ∅ = V by funext i; simp [A]]
      exact .refl _
    | @insert i S h₀ ih =>
      have hh := exchange_slot hi (he i) (hc i) (A S)
      have hV : update (A S) i (V i) = A S := by
        funext j
        by_cases hji : j = i <;> simp [A,hji,h₀]
      have hW : update (A S) i (W i) = A (insert i S) := by
        funext j
        by_cases hji : j = i <;> simp [A,hji]
      rw [hV,hW] at hh
      exact ih.trans hh
  simpa only [show A univ = W by funext i; simp [A]] using hs univ

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
