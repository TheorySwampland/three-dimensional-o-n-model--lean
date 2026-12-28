module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Frame

/-! A rectangular collar is a union of at most six rectangles,
including when the removed rectangle crosses its boundary. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip

open Stress.Fixed.Construction.Displacement.Report.Layer
open Ramp (mem_rect)

def piece (u v : Site × Site) (p : Fin 3 × Bool) : Site × Site :=
  if p.2 then
    (Function.update u.1 p.1 (max (u.1 p.1) (v.2 p.1 + 1)),u.2)
  else
    (u.1,Function.update u.2 p.1 (min (u.2 p.1) (v.1 p.1 - 1)))

def pieces (u v : Site × Site) := Finset.univ.image (piece u v)

theorem pieces_card (u v : Site × Site) : (pieces u v).card ≤ 6 :=
  Finset.card_image_le.trans (by decide)

theorem mem_piece {u v : Site × Site} {i : Fin 3} {b : Bool} {x : Site} :
    x ∈ rect (piece u v (i,b)) ↔
      x ∈ rect u ∧ (if b then v.2 i < x i else x i < v.1 i) := by
  rw [mem_rect,mem_rect]
  constructor
  · intro h
    have hh := h i
    cases b <;> simp [piece] at hh ⊢
    · refine ⟨fun j => ?_,by omega⟩
      by_cases hj : j = i
      · subst j
        omega
      simpa [piece,hj] using h j
    · refine ⟨fun j => ?_,by omega⟩
      by_cases hj : j = i
      · subst j
        omega
      simpa [piece,hj] using h j
  rintro ⟨h,h'⟩ j
  have hh := h j
  by_cases hj : j = i
  · subst j
    cases b <;> simp [piece] at h' ⊢ <;> omega
  cases b <;> simpa [piece,hj] using hh

theorem pieces_union (u v : Site × Site) :
    (pieces u v).biUnion rect = rect u \ rect v := by
  ext x
  rw [Finset.mem_biUnion,Finset.mem_sdiff]
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hu,hv⟩ := mem_piece.mp hx
    refine ⟨hu,fun hh => ?_⟩
    have h := mem_rect.mp hh i
    cases b <;> simp at hv <;> omega
  rintro ⟨hu,hv⟩
  rw [mem_rect] at hv
  obtain ⟨i,hi⟩ := not_forall.mp hv
  rcases lt_or_ge (x i) (v.1 i) with h|h
  · exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (i,false)),mem_piece.mpr ⟨hu,h⟩⟩
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (i,true)),
    mem_piece.mpr ⟨hu,lt_of_not_ge (fun he => hi ⟨h,he⟩)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip
