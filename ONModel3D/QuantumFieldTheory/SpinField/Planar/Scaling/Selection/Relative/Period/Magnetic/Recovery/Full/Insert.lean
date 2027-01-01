module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Socket

/-! A single input may be replaced modulo the exterior kernel.
An enlarged slot with enough clearance requires only equivalence
against remote tests in the unit ball convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow
open UniqueCFT.Rigidity.Arc (Jet)
open Slot (Mass point)
open Initial.Place (Invariant)
open Placement (Layout)
open Local (multiply)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u : ℝ} {n k : ℕ} {η : Wide}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    (h : Chart η P R) (g : Chart η Q R) (hr : Invariant F R)
    (L : Layout F q u k) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (i : Fin k) (x : Fin k → Slot.Local F q)
    {O : Family} (hO : Exterior F u O)

include g

theorem point_slot (w : Slot.Local F q) :
    testAt (Q O) (L.product η hA hq (Function.update (point η ∘ x) i (point η w))) =
      R (join O (L.assemble (Function.update x i w)).val) := by
  have he : Function.update (point η ∘ x) i (point η w) =
      fun l => point η (Function.update x i w l) := by
    funext l
    by_cases hl : l = i <;> simp [hl]
  rw [he,L.product_point,g.point_eq]

include h hr

include hO in
theorem socket_test (M : Mass F q) :
    testAt (Q O) (L.product η hA hq (Function.update (point η ∘ x) i M)) =
      testAt (P (socket L x i O)) M := by
  refine congrFun ((rows g O L hA hq (point η ∘ x) i).ext
    (normal_test (h.normal _)) (points F q η) (fun w => ?_)) M
  rw [Function.comp_apply,point_slot g,h.point_eq]
  exact (hr _ _ _ ((socket_exterior L x i hA hO).join hA w)
    (hO.join hA _) (socket_nodes L x i O w)).symm

include hO in
theorem socket_slot (V : Values n (Mass F q)) :
    slot i (testAt (Q O) ∘ L.product η hA hq) V (point η ∘ x) =
      pair (P (socket L x i O)) V := by
  rw [pair_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * basis n j)
    (socket_test h g hr L hA hq i x hO (V j))

variable {U V : Fin k → Values n (Mass F q)} (he : ∀ l, l ≠ i → U l = V l)

include he

theorem insert_of (ht : ∀ O, Exterior F u O → ∀ x : Fin k → Slot.Local F q,
    pair (P (socket L x i O)) (U i) = pair (P (socket L x i O)) (V i)) :
    multiply n (L.product η hA hq) U - multiply n (L.product η hA hq) V ∈ kernel Q := by
  have : Nonempty (Slot.Local F q) := ⟨Initial.Place.blank F q⟩
  rw [mem_kernel]
  intro O ho
  rw [pair_sub,sub_eq_zero]
  refine mixed i _ _ _ U V (points F q η) (rows g O L hA hq) (rows g O L hA hq) he ?_
  intro z
  rw [socket_slot h g hr L hA hq i z ho,socket_slot h g hr L hA hq i z ho]
  exact ht O ho z

theorem insert (ht : U i - V i ∈ kernel P) :
    multiply n (L.product η hA hq) U - multiply n (L.product η hA hq) V ∈ kernel Q := by
  refine insert_of h g hr L hA hq i he (fun O ho z => ?_)
  have hh := mem_kernel.mp ht _ (socket_exterior L z i hA ho)
  rwa [pair_sub,sub_eq_zero] at hh

theorem insert_remote (hc : Open L i)
    (ht : ∀ O, Mark.Book.Remote F O → pair (P O) (U i) = pair (P O) (V i)) :
    multiply n (L.product η hA hq) U - multiply n (L.product η hA hq) V ∈ kernel Q :=
  insert_of h g hr L hA hq i he fun _ ho z => ht _ (socket_remote L z i hA ho hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
