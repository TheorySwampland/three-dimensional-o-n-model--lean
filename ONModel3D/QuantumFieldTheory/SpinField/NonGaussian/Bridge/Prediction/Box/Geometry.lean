module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Support
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! A free bridge can leave a lattice cube only by visiting one of its six finite outer faces. The auxiliary volume is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open Filter MeasureTheory
open Threshold
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {o x y : Site} {r R : ℕ} {Λ : Finset Site} {a b : ↥Λ}
local notation "g" => freeGraph betaChi_pos.le Λ

abbrev Side := Fin 3 × Bool

def level (o : Site) (R : ℕ) (e : Side) : ℤ :=
  o e.1 + (if e.2 then (R:ℤ)+1 else -((R:ℤ)+1))

def face (o : Site) (R : ℕ) (e : Side) : Finset Site :=
  ((box (R+1)).image (o+·)).filter fun z => z e.1 = level o R e

theorem face_mem {e : Side} : x ∈ face o R e ↔ x-o ∈ box (R+1) ∧ x e.1 = level o R e := by
  simp only [face,Finset.mem_filter,Finset.mem_image]
  refine and_congr_left' ⟨?_,fun h => ⟨x-o,h,add_sub_cancel _ _⟩⟩
  rintro ⟨z,hz,rfl⟩
  simpa using hz

theorem face_gap (hx : x-o ∈ box r) (hr : 2*r ≤ R) (e : Side) :
    R < (2 * level o R e - x e.1 - x e.1).natAbs := by
  have h := (box_mem_iff _ _).mp hx e.1
  rw [Pi.sub_apply] at h
  unfold level
  split <;> omega

theorem inner_notMem (hx : x-o ∈ box r) (hr : 2*r ≤ R) (e : Side) :
    x ∉ face o R e := by
  intro h
  have h₁ := face_gap hx hr e
  have h₂ := (face_mem.mp h).2
  omega

theorem boundary (hx : x-o ∈ box R) (hy : y-o ∉ box R)
    (h : ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1) :
    ∃ e, y ∈ face o R e := by
  have ht (i : Fin 3) : -((R:ℤ)+1) ≤ y i-o i ∧ y i-o i ≤ (R:ℤ)+1 := by
    have hc := (box_mem_iff _ _).mp hx i
    rw [Pi.sub_apply] at hc
    rcases h with ⟨j,h|h⟩ <;> have hh := congrFun h i <;>
      simp only [Pi.add_apply,Pi.single_apply] at hh <;> split at hh <;> omega
  have hs : y-o ∈ box (R+1) := by
    rw [box_mem_iff]
    simpa only [Pi.sub_apply,Nat.cast_add,Nat.cast_one] using ht
  rw [box_mem_iff] at hy
  obtain ⟨i,hi⟩ := not_forall.mp hy
  rw [Pi.sub_apply] at hi
  rcases lt_or_ge (y i-o i) (-(R:ℤ)) with hl|hl
  · exact ⟨(i,false),face_mem.mpr ⟨hs,by have := ht i; simp [level]; omega⟩⟩
  exact ⟨(i,true),face_mem.mpr ⟨hs,by have := ht i; simp [level]; omega⟩⟩

theorem escape {w : List ↥Λ} (ha : a.val-o ∈ box R)
    (hw : ordinary g 1 a b w ≠ 0) (h : ¬∀ j ∈ w, j.val-o ∈ box R) :
    ∃ e : Side, ∃ j ∈ w, j.val ∈ face o R e := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨hj,hout⟩ := not_imp.mp hj
  have hf := Height.first_of_forall (hit := fun z : ↥Λ => z.val-o ∉ box R)
    (good := fun _ => True) hj hout (by simp)
  obtain ⟨u,i,v,rfl,hi,hu,_⟩ := hf.split
  have hne : a ≠ i := by rintro rfl; exact hi ha
  obtain ⟨z,hz,hjump⟩ := ordinary_last_step hne hw
  obtain ⟨e,he⟩ := boundary (not_not.mp (hu z hz)) hi (freeGraph_jump _ _ hjump)
  exact ⟨e,i,by simp,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
