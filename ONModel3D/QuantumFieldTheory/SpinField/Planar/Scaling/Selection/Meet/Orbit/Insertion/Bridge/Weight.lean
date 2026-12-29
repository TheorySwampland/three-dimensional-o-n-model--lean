module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Bridge.Definition

/-! The fresh outer spin word contributes the same factor at every
compatible value of the inner hidden word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Critical MeasureTheory
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Separation (Outside history remote)
open scoped Classical

variable {A H : Type} {r n j N : ℕ}

variable [Fintype A] (K : Site → Word H r → Law A)

def privateWeight (hN : j ≤ N) (v : Outside (Word H r) n N) (y : Word A j) : ℝ :=
  ∏ i : ↥(outer n j), (K i.val
    (v ⟨i.val,Finset.mem_sdiff.mpr ⟨Cut.box_subset hN (Finset.mem_sdiff.mp i.property).1,
      (Finset.mem_sdiff.mp i.property).2⟩⟩)).mass (extra n y i)

theorem split_transition (hj : n ≤ j) (hN : j ≤ N)
    (w : Word (Word H r) N) (y : Word A j) :
    (Separation.transition K (extract hN w)).mass y =
      privateWeight K hN (extra n w) y *
        (Separation.transition K (extract (hj.trans hN) w)).mass (extract hj y) := by
  let t (s : Site) := if hs : s ∈ box j then
    (K s (extract hN w ⟨s,hs⟩)).mass (y ⟨s,hs⟩) else 1
  have h := Finset.prod_sdiff (f := t) (Cut.box_subset hj)
  rw [← Finset.prod_coe_sort (box j \ box n) t,← Finset.prod_coe_sort (box n) t,
    ← Finset.prod_coe_sort (box j) t] at h
  have h₁ (s : ↥(outer n j)) :
      t s = (K s.val (extract hN w ⟨s.val,(Finset.mem_sdiff.mp s.property).1⟩)).mass (extra n y s) := by
    simp only [t,extra,dite_eq_left (Finset.mem_sdiff.mp s.property).1]
  have h₂ (s : ↥(box n)) :
      t s = (K s.val (extract (hj.trans hN) w s)).mass (extract hj y s) := by
    simp only [t,extract,dite_eq_left (Cut.box_subset hj s.property)]
  have h₃ (s : ↥(box j)) :
      t s = (K s.val (extract hN w s)).mass (y s) := by
    simp only [t,dite_eq_left s.property]
  change (∏ s : ↥(outer n j), t s) * (∏ s : ↥(box n), t s) = ∏ s : ↥(box j), t s at h
  simp_rw [h₁,h₂,h₃] at h
  exact h.symm

variable [Fintype H] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (q : Measure (Site → H)) [IsProbabilityMeasure q]

theorem outer_mass (hj : n ≤ j) (hN : j ≤ N)
    (h : Word (Word H r) n) (v : Outside (Word H r) n N) (y : Word A j) :
    (pair K q).real {p | history r n p.1 = h ∧ extended r n j N p = (y,v)} =
      privateWeight K hN v y *
        (pair K q).real {p | history r n p.1 = h ∧ remote r n N p = (extract hj y,v)} := by
  have he {m : ℕ} (t : Word A m) :
      {p : (Site → H) × (Site → A) | history r n p.1 = h ∧ extended r n m N p = (t,v)} =
      {p | history r N p.1 = glue n N h v ∧ word m Prod.snd p = t} := by
    ext p
    simp only [Set.mem_ofPred_eq,extended,Prod.mk.injEq,Separation.glued (hj.trans hN)]
    tauto
  change _ = _ * (pair K q).real {p | history r n p.1 = h ∧ extended r n n N p = (extract hj y,v)}
  rw [he y,he (extract hj y),Separation.joint_mass K q hN,Separation.joint_mass K q (hj.trans hN),
    split_transition K hj hN,extra_glue,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
