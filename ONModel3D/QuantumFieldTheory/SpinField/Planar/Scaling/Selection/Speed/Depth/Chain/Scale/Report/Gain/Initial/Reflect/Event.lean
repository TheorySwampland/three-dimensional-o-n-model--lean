module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Core
import Mathlib.Tactic.Linarith

/-! The two signs of a large local ratio and the two signs of a
large isolated core. Negative tests give a small signed sum at a
boundary with sufficient clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset StatisticalMechanics
open scoped Classical

variable {K : ℕ} {b : Bands K} {I : Finset Site} {L T : Site → ℝ} {θ η δ : ℝ}

def orient (s : Bool) (x : ℝ) : ℝ := if s then x else -x

def badPoint (L T : Site → ℝ) (θ δ : ℝ) (x : Site) : Prop :=
  θ < |L x| ∨ δ < |T x|

def badSet (L T : Site → ℝ) (θ δ : ℝ) (I : Finset Site) : Finset Site :=
  I.filter (badPoint L T θ δ)

/-- The first bit selects a large ratio or a large isolated core.
The second bit selects the direction. -/
def alarm (L T : Site → ℝ) (θ δ η : ℝ) (b : Bands K) (z : Site)
    (j : Fin (K ^ 2 + 1)) (e : Bool × Bool) : Prop :=
  if e.1 then θ < orient e.2 (L z)
  else
    (∀ x ∈ move z (box (b.core j)), |L x| ≤ θ) ∧
    (∀ x ∈ move z (box (b.edge j)), badPoint L T θ δ x → x ∈ move z (box (b.core j))) ∧
    η < orient e.2 (∑ x ∈ move z (box (b.core j)), T x)

/-- The sample passes all local tests and has no separated bad selection. -/
structure Ready (L T : Site → ℝ) (θ δ η : ℝ) (b : Bands K) (I : Finset Site) : Prop where
  sparse : Sparse K b.gap (badSet L T θ δ I)
  clear : ∀ z ∈ I, ∀ j e, ¬ alarm L T θ δ η b z j e

theorem Ready.ratio (h : Ready L T θ δ η b I) (x : Site) (hx : x ∈ I) : |L x| ≤ θ := by
  have h₁ := h.clear x hx 0 (true, true)
  have h₂ := h.clear x hx 0 (true, false)
  simp only [alarm, orient, ite_true, Bool.false_eq_true, ite_false, not_lt] at h₁ h₂
  exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

theorem Ready.core_bound (h : Ready L T θ δ η b I) {z : Site} (hz : z ∈ I)
    (j : Fin (K ^ 2 + 1)) (hs : move z (box (b.edge j)) ⊆ I)
    (ha : ∀ x ∈ move z (box (b.edge j)), badPoint L T θ δ x → x ∈ move z (box (b.core j))) :
    |∑ x ∈ move z (box (b.core j)), T x| ≤ η := by
  have hc (x : Site) (hx : x ∈ move z (box (b.core j))) : |L x| ≤ θ := by
    apply h.ratio x
    have hm : x - z ∈ box (b.core j) := (mem_move z (x-z)).mp (by simpa using hx)
    exact hs (by simpa using (mem_move z (x-z)).mpr (Critical.Cut.box_subset (b.inside j) hm))
  by_contra! hn
  rcases lt_abs.mp hn with h₁ | h₂
  · exact h.clear z hz j (false, true) (by
      simp only [alarm, orient, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨hc, ha, h₁⟩)
  exact h.clear z hz j (false, false) (by
    simp only [alarm, orient, Bool.false_eq_true, ite_false]
    exact ⟨hc, ha, h₂⟩)

theorem inside_move {z : Site} {n r : ℕ} (hb : ‖z‖ + (r : ℝ) ≤ (n : ℝ)) :
    move z (box r) ⊆ box n := by
  intro x hx
  have hm : x - z ∈ box r := (mem_move z (x-z)).mp (by simpa using hx)
  have h₁ : ‖x‖ ≤ ‖z‖ + ‖x-z‖ := by simpa using norm_add_le z (x-z)
  exact Critical.mem_box_norm.mpr (h₁.trans ((add_le_add le_rfl
    (Critical.mem_box_norm.mp hm)).trans hb))

/-- Retain all bad sites up to the clear radius, including the buffer
outside the desired summation box. -/
theorem Ready.calm (h : Ready L T θ δ η b I) {n : ℕ} (hn : box n ⊆ I)
    (hc : ∀ z ∈ badSet L T θ δ I, z ∈ box n → ‖z‖ + (b.span : ℝ) ≤ (n : ℝ))
    {J : Finset Site} (hj : J ⊆ box n) :
    Calm b J (badSet L T θ δ I ∩ box n) T η δ := by
  refine ⟨h.sparse.mono inter_subset_left, ?_, ?_⟩
  · intro x hx he
    by_contra! ht
    exact he (mem_inter.mpr ⟨mem_filter.mpr ⟨hn (hj hx), Or.inr ht⟩, hj hx⟩)
  intro j z hz htest
  obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
  have hs : move z (box (b.edge j)) ⊆ box n :=
    inside_move ((add_le_add le_rfl (Nat.cast_le.mpr (b.bound j))).trans (hc z hz₁ hz₂))
  refine h.core_bound (hn hz₂) j (hs.trans hn) ?_
  intro x hx he
  exact htest x (mem_inter.mpr ⟨mem_filter.mpr ⟨hn (hs hx), he⟩, hs hx⟩) hx

/-- No loss of volume in one large box if the bad sites already
avoid the boundary. -/
theorem Ready.bound {n : ℕ} (h : Ready L T θ δ η b (box n)) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hc : ∀ z ∈ badSet L T θ δ (box n), ‖z‖ + (b.span : ℝ) ≤ (n : ℝ)) :
    |∑ i ∈ box n, T i| ≤ (K : ℝ) * η + ((box n).card : ℝ) * δ := by
  have hs := h.calm (n := n) (by exact fun _ hx => hx) (fun z hz _ => hc z hz)
    (J := box n) fun _ hx => hx
  exact hs.bound hη hδ (fun _ hx => hx) fun z hz _ => hc z (mem_inter.mp hz).1

private theorem Ready.trim (h : Ready L T θ δ η b I) {a : ℕ}
    (ha : box (a + 2 * b.span * (2 * K)) ⊆ I) : ∃ S, Calm b (box a) S T η δ := by
  obtain ⟨n, h₁, h₂, h₃⟩ := common_radius h.sparse h.sparse b.pos b.gap_le a
  exact ⟨_, h.calm ((Critical.Cut.box_subset h₂).trans ha)
    (fun z hz => h₃ z (mem_union_left _ hz)) (Critical.Cut.box_subset h₁)⟩

/-- Two records may use a common interior boundary even when the
outer summation boundary itself passes through a clump. -/
theorem Ready.difference {L' T' : Site → ℝ} (h : Ready L T θ δ η b I)
    (h' : Ready L' T' θ δ η b I) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (a : ℕ) (ha : box (a + 2 * b.span * (2 * K) + 2 * b.span * (2 * K)) ⊆ I)
    (he : ∀ i ∈ I, i ∉ box a → T i = T' i) :
    |(∑ i ∈ I, T i) - ∑ i ∈ I, T' i| ≤ 2 * ((K : ℝ) * η + (I.card : ℝ) * δ) := by
  obtain ⟨_, hc⟩ := h.trim ha
  obtain ⟨_, hc'⟩ := h'.trim ha
  let t := a + 2 * b.span * (2 * K)
  have hi : box t ⊆ I := (Critical.Cut.box_subset (Nat.le_add_right t _)).trans ha
  have ht : box a ⊆ box t := Critical.Cut.box_subset (Nat.le_add_right a _)
  have hh : (∑ i ∈ box t, (T i - T' i)) = ∑ i ∈ I, (T i - T' i) :=
    sum_subset hi fun i hi' hn => sub_eq_zero.mpr (he i hi' fun hx => hn (ht hx))
  rw [← sum_sub_distrib, ← hh, sum_sub_distrib]
  refine (hc.difference hc' hη hδ a (fun _ hx => hx) fun i hi' => he i (hi hi')).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hi)) hδ)) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
