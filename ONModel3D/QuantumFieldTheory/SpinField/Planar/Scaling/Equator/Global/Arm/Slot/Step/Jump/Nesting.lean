module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Layout
import Mathlib.Tactic.Linarith

/-! # Nesting of the rectangular payments

At half width the old buffer is horizontal throughout the new
frame. Its union with the paid rectangle cuts out exactly one new
step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

theorem half_area (d : Side) (p : Pole) (r l : ℝ) :
    area d p r (l/2) ⊆ area d p r l := by
  intro z hz
  simp only [area,Frame.zone,patch,Frame.x,Frame.y,mem_ofPred_eq,abs_lt] at hz ⊢
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hz
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hx,hx',hy,hy']

theorem cap_area (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/64) :
    cap d p r l ⊆ area d p r l := by
  rintro z ⟨hz,hy⟩
  obtain ⟨ht,hc,hx⟩ := mem_tip.mp hz
  have he : |z.im| = rise p z := by rw [← rise_abs p,abs_of_pos (show 0 < rise p z from hy)]
  have hp := (chord_pos ht).trans_le hc
  have hm := mul_le_mul_of_nonneg_right hu (mul_pos hl hr).le
  simp only [area,Frame.zone,patch,Frame.x,Frame.y,mem_ofPred_eq,abs_lt]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [ht,hx,hp,he,hm,depth hr hz,mul_pos hl hr]

theorem cover (d : Side) (p : Pole) (hr : 0 < r) (l : ℝ) :
    cap d p r l ⊆ cap d p r (l/2) ∪ block d p r l := by
  rintro z ⟨hz,hy⟩
  obtain ⟨ht,hc,hx⟩ := mem_tip.mp hz
  have he : |z.im| = rise p z := by rw [← rise_abs p,abs_of_pos (show 0 < rise p z from hy)]
  rcases lt_or_ge (along d z) (l/2*r) with hx'|hx'
  · exact Or.inl ⟨mem_tip.mpr ⟨ht,hc,hx'⟩,hy⟩
  exact Or.inr ⟨⟨hx',hx⟩,by linarith only [he,depth hr hz],by linarith only [he,ht]⟩

theorem disjoint_block (d : Side) (p : Pole) (r l : ℝ) :
    Disjoint (cap d p r (l/2)) (block d p r l) :=
  disjoint_left.mpr fun _ h h' => not_lt_of_ge h'.1.1 (mem_tip.mp h.1).2.2

theorem disjoint_wall (d : Side) (p : Pole) (c : ℝ) (hr : 0 < r) (hl : 0 < l) :
    Disjoint (cap d p r (l/2) ∪ block d p r l) (wall d p r l c) := by
  refine disjoint_left.mpr fun z h hz => ?_
  have h₁ : (if along d z < l*r then (0:ℝ) else -c) ≤ rise p z - r := hz.2
  rcases h with h|h
  · obtain ⟨ht,_,hx⟩ := mem_tip.mp h.1
    have hv : along d z < l*r := hx.trans_le
      (mul_le_mul_of_nonneg_right (half_le_self hl.le) hr.le)
    rw [ite_eq_left hv] at h₁
    have he : |z.im| = rise p z := by rw [← rise_abs p,abs_of_pos (show 0 < rise p z from h.2)]
    linarith only [ht,he,h₁]
  rw [ite_eq_left h.1.2] at h₁
  exact not_lt_of_ge h₁ h.2.2

theorem next_wall (d : Side) (p : Pole) (c : ℝ) (hr : 0 < r) (hl : 0 < l) :
    wall d p r (l/2) (l^2*r) =
      (wall d p r l c ∪ block d p r l) ∩ area d p r (l/2) := by
  ext z
  by_cases hz : z ∈ area d p r (l/2)
  · have ha := half_area d p r l hz
    have hx : along d z < l*r := by
      have he := (abs_lt.mp hz.1).2
      simp only [patch,Frame.x] at he
      linarith only [he,mul_pos hl hr]
    simp only [wall,block,Set.mem_inter_iff,Set.mem_union,mem_ofPred_eq,mem_Ico,
      hz,ha,hx,true_and,and_true]
    have hp : -(l^2*r) ≤ 0 := neg_nonpos.mpr (by positivity)
    split_ifs <;> grind
  simp only [wall,Set.mem_inter_iff,hz,false_and,and_false]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump
end
