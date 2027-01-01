module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Insert

/-! Changing a child scale amounts to shrinking that single input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow
open UniqueCFT.Rigidity.Arc (Jet)
open Slot (Mass point Room scale)
open Initial (Tested)
open Initial.Window (shrink reduced shrink_point shrink_tested)
open Initial.Place (Invariant)
open Placement (Layout)
open Local (multiply)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u γ : ℝ} {n k d : ℕ} {η : Wide}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {L T : Layout F q u k} {i : Fin k}

structure Aligned (L T : Layout F q u k) (i : Fin k) (d : ℕ) : Prop where
  center : T.center = L.center
  other : ∀ j, j ≠ i → T.scale j = L.scale j
  scale_eq : T.scale i = L.scale i * scale F d

theorem normal_shrink (r : Room F q η γ) (d : ℕ) {f : Mass F q → Jet ℂ n}
    (hf : Normal (tests F q) f) : Normal (tests F q) (fun x => f (shrink r d x)) := by
  intro l
  obtain ⟨a,ha,he⟩ := hf l
  obtain ⟨B,hB⟩ := (show Tested a from ha)
  obtain ⟨A,hA⟩ := shrink_tested r d B
  exact ⟨(N.eval (Slot.Local F q)).flip A,show Tested _ from ⟨A,fun _ => rfl⟩,
    fun x => (he _).trans ((hB _).trans (hA x))⟩

variable (r : Room F q η γ) (g : Chart η Q R) (e : Aligned L T i d)
    (x : Fin k → Slot.Local F q) {O : Family}

include e

theorem Aligned.atom (w : Slot.Local F q) :
    T.assemble (Function.update x i w) =
      L.assemble (Function.update x i (reduced r d w)) := by
  apply Subtype.ext
  refine congrArg Placement.stack (funext fun j => ?_)
  rw [Layout.families,Layout.families,e.center]
  by_cases hj : j = i
  · subst j
    rw [Function.update_self,Function.update_self,e.scale_eq,Placement.place,Placement.place,
      reduced,Mark.scale_scale]
  rw [Function.update_of_ne hj,Function.update_of_ne hj,e.other j hj]

include g

theorem Aligned.test (M : Mass F q) :
    testAt (Q O) (T.product η r.fit.one r.upper (Function.update (point η ∘ x) i M)) =
      testAt (Q O) (L.product η r.fit.one r.upper
        (Function.update (point η ∘ x) i (shrink r d M))) := by
  refine congrFun ((rows g O T r.fit.one r.upper (point η ∘ x) i).ext
    (normal_shrink r d (rows g O L r.fit.one r.upper (point η ∘ x) i))
      (points F q η) (fun w => ?_)) M
  rw [Function.comp_apply,Function.comp_apply,point_slot g,shrink_point,point_slot g,e.atom r]

theorem Aligned.insert (h : Chart η P R) (hr : Invariant F R) (hc : Open L i)
    {U V : Fin k → Values n (Mass F q)} (he : ∀ j, j ≠ i → U j = V j)
    (ht : ∀ O, Mark.Book.Remote F O →
      pair (P O) (fun l => shrink r d (U i l)) = pair (P O) (V i)) :
    multiply n (T.product η r.fit.one r.upper) U -
      multiply n (L.product η r.fit.one r.upper) V ∈ kernel Q := by
  have : Nonempty (Slot.Local F q) := ⟨Initial.Place.blank F q⟩
  rw [mem_kernel]
  intro O ho
  rw [pair_sub,sub_eq_zero]
  refine mixed i _ _ _ U V (points F q η) (rows g O T r.fit.one r.upper)
    (rows g O L r.fit.one r.upper) he ?_
  intro z
  rw [socket_slot h g hr L r.fit.one r.upper i z ho,
    ← ht _ (socket_remote L z i r.fit.one ho hc),
    ← socket_slot h g hr L r.fit.one r.upper i z ho]
  exact Finset.sum_congr rfl fun l _ => congrArg (· * basis n l) (e.test r g z (U i l))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
