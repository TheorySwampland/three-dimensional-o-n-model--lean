module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Cover.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Surgery
import Mathlib.Tactic.FinCases

/-! Off-cut equality and the cardinal cost of a finite list of covers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam

variable {I : Type} [Fintype I]

theorem face_subset_vertical (D : Shape I) (L : ℕ+) (i : I) (j : Fin 2)
    (p : Piece (D i (other j)).val L.val) : face D L i j p ⊆ vertical D L := by
  intro e he
  obtain ⟨hj,_,hend,_⟩ := mem_face.mp he
  exact mem_vertical.mpr ⟨j,hj,hend⟩

theorem panel_subset_temporal (D : Shape I) (L : ℕ+) (b : Bool) (i : I)
    (p : Piece (D i 0).val (D i 1).val) : panel D L b i p ⊆ temporal D L := by
  intro e he
  obtain ⟨hj,hend,_,_,_⟩ := mem_panel.mp he
  exact mem_temporal.mpr ⟨hj,hend⟩

theorem spatial_off_cut {D : Shape I} (L : ℕ+) (s : Gluing D) :
    let G := period (fun z : ZMod L.val => z+1) (s.step 0) (s.step 1)
    let H := period (fun z : ZMod L.val => z+1) ((Gluing.flat D).step 0) ((Gluing.flat D).step 1)
    ∀ e ∉ vertical D L, G.start e = H.start e ∧ G.stop e = H.stop e := by
  dsimp only
  rintro ⟨⟨z,x⟩,j⟩ he
  refine ⟨rfl,?_⟩
  have hstep (k : Fin 2) (h : j = k.succ) : s.step k x = (Gluing.flat D).step k x := by
    have hi : x.coord k+1 < (D x.tile k).val := by
      by_contra! hh
      exact he (mem_vertical.mpr ⟨k,h,hh⟩)
    simp only [Gluing.step,dite_eq_left hi]
  fin_cases j
  · rfl
  · exact Prod.ext rfl (hstep 0 rfl)
  · exact Prod.ext rfl (hstep 1 rfl)

theorem temporal_off_cut {D : Shape I} (L : ℕ+) (s : Gluing D) :
    let G := period (Clock.next L false) (s.step 0) (s.step 1)
    let H := period (Clock.next L true) (s.step 0) (s.step 1)
    ∀ e ∉ temporal D L, G.start e = H.start e ∧ G.stop e = H.stop e := by
  dsimp only
  rintro ⟨⟨z,x⟩,j⟩ he
  refine ⟨rfl,?_⟩
  fin_cases j
  · have hz : z.2+1 ≠ 0 := fun hz => he (mem_temporal.mpr ⟨rfl,hz⟩)
    change (Clock.next L false z,x) = (Clock.next L true z,x)
    simp only [Clock.next,ite_eq_right hz]
  · rfl
  · rfl

/-- Sum the uniform bound on each member list over a finite index set. -/
theorem cover_card_cost {J : Type} [Fintype J] {α : J → Type} (S : ∀ j, Finset (α j)) (K B : ℝ)
    (h : ∀ j, ((S j).card : ℝ)*K ≤ B) :
    (Fintype.card (Σ j, ↥(S j)) : ℝ)*K ≤ (Fintype.card J : ℝ)*B := by
  rw [Fintype.card_sigma,Nat.cast_sum,Finset.sum_mul]
  simp only [Fintype.card_coe]
  exact (Finset.sum_le_sum fun j _ => h j).trans_eq (by simp [nsmul_eq_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam
end
