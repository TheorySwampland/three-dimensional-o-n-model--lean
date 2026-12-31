module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Threshold

/-! Away from the center of a cut the complete item survives on at least one side whenever it contributes a bin. At the center only the two levels incident to the cut can be lost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Finset
open scoped Classical

def loss (B : ℝ) (q : Sphere) : Finset Bin :=
  {(q.1,level B q.2.val-1),(q.1,level B q.2.val)}

variable {B : ℝ} {q : Sphere} {x : Item} {z : Bin} (hB : 1 < B)

theorem card_loss (B : ℝ) (q : Sphere) : (loss B q).card ≤ 2 :=
  (card_insert_le _ _).trans (by rw [card_singleton])

theorem off_center (hB : 1 < B) (hx : x.center ≠ q.1) (hz : z ∈ band B x) :
    ((q,x) ∈ lowSet ∧ z ∈ band B (lowItem B q x)) ∨
      ((q,x) ∈ highSet B ∧ z ∈ band B (highItem B (one_pos.trans hB) q x)) := by
  have hlt := of_level_lt hB (x.last_pos hB.le)
    ((mem_band.mp hz).2.1.trans_lt (mem_band.mp hz).2.2)
  have hlo : lowItem B q x = x := by
    rcases x with a|⟨v,r,n⟩
    · rfl
    change v ≠ q.1 at hx
    simp [lowItem,hx]
  have hhi : highItem B (one_pos.trans hB) q x = x := by
    rcases x with a|⟨v,r,n⟩
    · rfl
    change v ≠ q.1 at hx
    simp [highItem,hx]
  rw [hlo,hhi]
  rcases lt_or_ge (radius (x.center-q.1) + x.first) q.2.val with h|h
  · exact Or.inl ⟨h,hz⟩
  exact Or.inr ⟨h.trans_lt (add_lt_add_right hlt _),hz⟩

theorem concentric (hB : 1 < B) {r : Spacing} {n : ℕ}
    (hz : z ∈ band B (.inr (q.1,r,n))) (hl : z ∉ loss B q) :
    ((q,Sum.inr (q.1,r,n)) ∈ lowSet ∧ z ∈ band B (lowItem B q (.inr (q.1,r,n)))) ∨
      ((q,Sum.inr (q.1,r,n)) ∈ highSet B ∧
        z ∈ band B (highItem B (one_pos.trans hB) q (.inr (q.1,r,n)))) := by
  rw [mem_band,level_last hB] at hz
  obtain ⟨v,m⟩ := z
  change q.1 = v ∧ level B r.val ≤ m ∧ m < level B r.val + n at hz
  obtain ⟨rfl,hm,hn⟩ := hz
  simp only [loss,mem_insert,mem_singleton,Prod.mk.injEq, true_and,not_or] at hl
  have hzero : radius (0 : Point 2) = 0 := by simp [radius]
  rcases lt_or_ge (m+1) (level B q.2.val) with h|h
  · obtain ⟨h₁,h₂⟩ := first_piece hB r.property q.2.property hm hn h
    refine Or.inl ⟨?_,?_⟩
    · change radius (q.1-q.1) + r.val < q.2.val
      rwa [sub_self,hzero,zero_add]
    rw [mem_band,level_last hB]
    simp only [lowItem,Sum.map_inr,ite_true]
    exact ⟨rfl,hm,h₂⟩
  obtain ⟨h₁,h₂⟩ := last_piece (R := q.2.val) hB r.property hm hn (by omega)
  refine Or.inr ⟨?_,?_⟩
  · change q.2.val < radius (q.1-q.1) + r.val * B^n
    rwa [sub_self,hzero,zero_add]
  rw [mem_band,level_last hB]
  simp only [highItem,Sum.map_inr,ite_true]
  refine ⟨rfl,?_,?_⟩
  · change level B (r.val*B^(within B r.val q.2.val n)) ≤ m
    rwa [level_step hB r.property]
  change m < level B (r.val*B^(within B r.val q.2.val n)) +
    ((n - within B r.val q.2.val n : ℕ) : ℤ)
  rw [level_step hB r.property]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
