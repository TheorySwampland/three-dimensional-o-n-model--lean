module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! A comparison of two arbitrary comparable grids still uses at most thirty-six auxiliary supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge

open Set Metric Filter MeasureTheory
open Refined.Section (Allowed Support Bound)
open Refined.Cell (envelope)
open Refined.Dyadic (Original Spaced Small Supports cost step Decay)
open scoped ENNReal Topology Classical

variable {i j : ℂ × ℝ} {a b t s R κ u v C γ : ℝ}
    {K : Finset (ℂ × ℝ)} {n k : ℕ} {U A B E : Set ℂ}
private theorem exists_extra (h : Support (envelope κ) E a b 12 U)
    (hk : κ ∈ Ioo (1:ℝ) 2) (hi : U ⊆ envelope κ) (ho : Original (envelope κ) E K) :
    ∃ L : Finset (ℂ × ℝ), L.card ≤ 12 ∧ (∀ i ∈ L, Allowed a b i ∧ i.2 ≤ 12) ∧
      frontier U ⊆ ⋃ i ∈ K ∪ L, sphere i.1 i.2 := by
  classical
  obtain ⟨J,hj,ha,hf⟩ := h
  let L := J.filter (fun i => i.2 ≤ 12)
  refine ⟨L,(Finset.card_filter_le ..).trans hj,?_,?_⟩
  · intro i hv
    exact ⟨ha i (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩
  intro z hz
  rcases hf hz with h|h
  · obtain ⟨i,hk,hz⟩ := mem_iUnion₂.mp (ho.2 h)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inl hk),hz⟩
  obtain ⟨i,hj,hz'⟩ := mem_iUnion₂.mp h
  have hu := mem_closedBall_zero_iff.mp
    (closure_ball_subset_closedBall (closure_mono hi (frontier_subset_closure hz)))
  have hd : i.2 ≤ 12 := by
    have he := mem_sphere.mp hz'
    rw [dist_eq_norm] at he
    unfold Cell.chartRadius at hu
    linarith only [hu,he,hk.2,Section.axis_norm (ha i hj).1,norm_sub_le z i.1]
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hj,hd⟩)),hz'⟩

theorem supports (hK : Original (envelope κ) E K) (hk : κ ∈ Ioo (1:ℝ) 2)
    (hc : Grid K a b) (hR : 12 ≤ R)
    (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R)
    (h : Section.Cut (envelope κ) E a b U A B) :
    ∃ L, Supports L (min a b) R (K.card+36) U A B := by
  classical
  obtain ⟨J,hj,hj',hu⟩ := exists_extra h.support₀ hk
    ((subset_union_left.trans subset_union_left).trans h.inside) hK
  obtain ⟨L,hl₁,hl',ha⟩ := exists_extra h.support₁ hk
    ((subset_union_right.trans subset_union_left).trans h.inside) hK
  obtain ⟨P,hp,hp',hb⟩ := exists_extra h.support₂ hk (subset_union_right.trans h.inside) hK
  let F := K ∪ J ∪ L ∪ P
  have hf : ∀ i ∈ F, i ∈ K ∨ (Allowed a b i ∧ i.2 ≤ 12) := by
    intro i hi
    simp only [F,Finset.mem_union] at hi
    rcases hi with ((hi|hi)|hi)|hi
    · exact .inl hi
    · exact .inr (hj' i hi)
    · exact .inr (hl' i hi)
    exact .inr (hp' i hi)
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · have h₁ := Finset.card_union_le K J
    have h₂ := Finset.card_union_le (K ∪ J) L
    have h₃ := Finset.card_union_le (K ∪ J ∪ L) P
    unfold F
    omega
  · intro i hi
    rcases hf i hi with h|⟨h,h'⟩
    · exact hr _ h
    exact ⟨by linarith only [Section.axis_norm h.1,hR],h'.trans hR⟩
  · exact fun i hi => hc.inner ((hf i hi).imp_right And.left)
  · exact fun i hi j hj => hc.gap (hf i hi) (hf j hj)
  intro z hz
  rcases hz with (hz|hz)|hz
  · obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (hu hz)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hi))),hz⟩
  · obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (ha hz)
    refine mem_iUnion₂.mpr ⟨i,?_,hz⟩
    simp only [F,Finset.mem_union] at hi ⊢
    tauto
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (hb hz)
  refine mem_iUnion₂.mpr ⟨i,?_,hz⟩
  simp only [F,Finset.mem_union] at hi ⊢
  tauto


theorem small (hK : Original (envelope κ) E K) (hk : κ ∈ Ioo (1:ℝ) 2)
    (hc : Grid K a b) (ha : a ≤ 2*b) (hb : b ≤ 2*a) (hR : 12 ≤ R)
    (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R)
    (h : Section.Cut (envelope κ) E a b U A B) :
    Dyadic.Small (K.card+36) (min a b) R U A B := by
  refine ⟨h.open₀,h.open₁,h.open₂,h.inside.trans ?_,h.left,h.right,?_,?_,
    supports hK hk hc hR hr h⟩
  · apply ball_subset_ball
    unfold Cell.chartRadius
    linarith only [hk.2]
  · intro z hz v hv
    refine le_trans ?_ (h.far z hz v hv)
    unfold Section.distance
    rcases le_total a b with hl|hl
    · rw [min_eq_left hl,min_eq_left (by linarith only [hl] : a/8 ≤ b/8)]
      linarith only
    rw [min_eq_right hl,min_eq_right (by linarith only [hl] : b/8 ≤ a/8)]
    linarith only
  intro z hz v hv
  refine (h.small z hz v hv).trans ?_
  unfold Section.size
  rcases le_total a b with hl|hl
  · rw [min_eq_left hl,max_eq_right hl]
    linarith only [hb]
  rw [min_eq_right hl,max_eq_left hl]
  linarith only [ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge
end
