module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-! Removing remote circles from a strip description leaves a
bounded list of supports. It covers the entire condition and
both measured regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {R t s : ℝ} {n k : ℕ}

open Refined.Section (Axis Allowed)
variable {c d : ℂ} {i j : ℂ × ℝ} {K : Finset (ℂ × ℝ)}

open Metric
open Refined.Section (Support Bound charge)
open Refined.Cell (envelope)

variable {κ : ℝ} {E U A B : Set ℂ}

theorem bounded (K : Finset (ℂ × ℝ)) :
    ∃ R : ℝ, 12 ≤ R ∧ ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R := by
  obtain ⟨r,hr⟩ := (K.finite_toSet.image (fun i : ℂ × ℝ => ‖i.1‖ + |i.2|)).bddAbove
  refine ⟨max 12 r,le_max_left ..,fun i hi => ?_⟩
  have hl : ‖i.1‖ + |i.2| ≤ max 12 r :=
    (hr (mem_image_of_mem _ (show i ∈ (K : Set (ℂ × ℝ)) from hi))).trans (le_max_right ..)
  exact ⟨by linarith only [hl,abs_nonneg i.2],by linarith only [hl,norm_nonneg i.1,le_abs_self i.2]⟩

private theorem exists_extra (h : Support (envelope κ) E (2*s) s 12 U)
    (hk : κ ∈ Ioo (1:ℝ) 2) (hi : U ⊆ envelope κ) (ho : Original (envelope κ) E K) :
    ∃ L : Finset (ℂ × ℝ), L.card ≤ 12 ∧ (∀ i ∈ L, Allowed (2*s) s i ∧ i.2 ≤ 12) ∧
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

structure Supports (K : Finset (ℂ × ℝ)) (s R : ℝ) (n : ℕ) (U A B : Set ℂ) : Prop where
  count : K.card ≤ n
  centers : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R
  inner : ∀ i ∈ K, s^4 ≤ i.2
  gap : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → s^4 ≤ dist i j
  covers : frontier U ∪ frontier A ∪ frontier B ⊆ ⋃ i ∈ K, sphere i.1 i.2

theorem supports (hK : Original (envelope κ) E K) (hk : κ ∈ Ioo (1:ℝ) 2)
    (hc : Spaced K s) (hs : 0 < s) (hl : s ≤ 1) (hR : 12 ≤ R)
    (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R)
    (h : Section.Cut (envelope κ) E (2*s) s U A B) :
    ∃ L, Supports L s R (K.card+36) U A B := by
  classical
  obtain ⟨J,hj,hj',hu⟩ := exists_extra h.support₀ hk
    ((subset_union_left.trans subset_union_left).trans h.inside) hK
  obtain ⟨L,hl₁,hl',ha⟩ := exists_extra h.support₁ hk
    ((subset_union_right.trans subset_union_left).trans h.inside) hK
  obtain ⟨P,hp,hp',hb⟩ := exists_extra h.support₂ hk (subset_union_right.trans h.inside) hK
  let F := K ∪ J ∪ L ∪ P
  have hf : ∀ i ∈ F, i ∈ K ∨ (Allowed (2*s) s i ∧ i.2 ≤ 12) := by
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
  · intro i hi
    rcases hf i hi with h|⟨h,_⟩
    · exact hc.1 _ h
    exact (fourth_le hs hl).trans (radius hs h)
  · exact fun i hi j hj => hc.union hs hl ((hf i hi).imp_right And.left)
      ((hf j hj).imp_right And.left)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic
