module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Definition
import Mathlib.Tactic.Linarith

/-! A bound on the terminal clock in every small cube controls the
initial segment and the neighbors of any later mark. The two long
segments then supply a pair of separated time marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped Classical

variable {N j l : ℕ} {ν : State} {V : Contact.Annulus} {x : Cell N} {L S τ : ℝ}
    {p r s t : Cell N → ℝ}

private theorem local_time {z : Site} (hz : z ∈ box ((V.C+3)*2^j))
    (hL : L ≤ (2:ℝ)^(j-l)) (h1 : t ≤ 1) (ho : ¬ Chosen.Overflow ν V j l τ t)
    {D : Finset (Cell N)} (hD : ∀ i ∈ D, dist i.val z < L) :
    Marked.stay D t ≤ τ * Contact.clock ν j := by
  have hl : Marked.stay (Prediction.observedSites (box N)
      (Prediction.region z (2^(j-l)))) t ≤ τ * Contact.clock ν j :=
    le_of_not_gt fun h => ho ⟨z,hz,h⟩
  refine le_trans ?_ hl
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sub_nonneg.mpr (h1 i))
  intro i hi
  rw [Prediction.mem_observedSites,Prediction.mem_region,Critical.mem_box_norm,
    Nat.cast_pow,Nat.cast_two,← dist_eq_norm]
  exact (hD i hi).le.trans hL

private theorem center (hx : x.val ∈ Contact.region V j) :
    x.val ∈ box ((V.C+3)*2^j) :=
  Critical.Cut.box_subset (Nat.mul_le_mul_right _ (by omega : V.C + 2 ≤ V.C + 3)) hx

theorem small_inside (hx : x.val ∈ Contact.region V j) (hL : L ≤ (2:ℝ)^(j-l))
    (_ht : 0 ≤ t) (h1 : t ≤ 1) (ho : ¬ Chosen.Overflow ν V j l τ t) :
    Marked.stay (Finset.univ.filter (ball x.val L)) t ≤ τ * Contact.clock ν j :=
  local_time (center hx) hL h1 ho fun _ hi => (Finset.mem_filter.mp hi).2

private theorem remove {z : Site} (hz : z ∈ box ((V.C+3)*2^j))
    (h1 : t ≤ 1) (ho : ¬ Chosen.Overflow ν V j l τ t)
    (D : Finset (Cell N)) (f : Cell N → ℝ) (hf : ∀ i, f i ≤ 1-t i) :
    ∑ i ∈ D, f i ≤ τ * Contact.clock ν j +
      ∑ i ∈ D.filter (fun i => (2:ℝ)^(j-l) ≤ dist i.val z), f i := by
  let P := fun i : Cell N => (2:ℝ)^(j-l) ≤ dist i.val z
  have hs := Finset.sum_filter_add_sum_filter_not D P f
  rw [← hs,add_comm]
  exact add_le_add ((Finset.sum_le_sum (fun i _ => hf i)).trans
    (local_time hz le_rfl h1 ho fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2)) le_rfl

private theorem outer (hx : x.val ∈ Contact.region V j) (hS : S ≤ (2:ℝ)^j)
    {i : Cell N} (hi : dist i.val x.val < S) :
    i.val ∈ box ((V.C+3)*2^j) := by
  rw [Contact.region,Critical.mem_box_norm] at hx
  rw [Critical.mem_box_norm,show V.C+3 = V.C+2+1 by omega,add_mul,one_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_two]
  rw [dist_eq_norm] at hi
  exact (norm_le_norm_sub_add i.val x.val).trans (by
    rw [add_comm]
    exact add_le_add hx (hi.le.trans hS))

private theorem retain {R : ℝ} (h : Kept (ball x.val S) p r) :
    (∑ i ∈ Finset.univ.filter (fun i : Cell N => R ≤ dist i.val x.val), (p i-r i)) =
      ∑ i ∈ band x.val R S, (p i-r i) := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  intro i hi hn
  have hh : ¬ ball x.val S i := fun h' => hn (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2,h'⟩)
  rw [h.2.2 i hh,sub_self]

theorem separation (hx : x.val ∈ Contact.region V j) (hL : L ≤ (2:ℝ)^(j-l))
    (hS : S ≤ (2:ℝ)^j) (hm : 0 ≤ τ * Contact.clock ν j)
    (hp : Kept (ball x.val L) 1 p) (hr : Kept (ball x.val S) p r)
    (hs : Kept (ball x.val S) r s) (_ht : 0 ≤ t) (hts : t ≤ s)
    (ho : ¬ Chosen.Overflow ν V j l τ t)
    (ha : 3 * (τ * Contact.clock ν j) ≤ Marked.stay Finset.univ r)
    (hb : 3 * (τ * Contact.clock ν j) ≤
      Marked.stay Finset.univ s - Marked.stay Finset.univ r) :
    separated x.val ((2:ℝ)^(j-l)) S (τ * Contact.clock ν j) p r s := by
  have htr := hts.trans hs.2.1
  have hr1 := hr.2.1.trans hp.2.1
  have ht1 := htr.trans hr1
  have h₁ := remove (center hx) ht1 ho Finset.univ (fun i => 1-r i)
    (fun i => sub_le_sub_left (htr i) _)
  let D := band (N := N) x.val ((2:ℝ)^(j-l)) S
  let m := τ * Contact.clock ν j
  have h₁' : m ≤ ∑ i ∈ D, (p i-r i) := by
    have he : (∑ i ∈ Finset.univ.filter
        (fun i : Cell N => (2:ℝ)^(j-l) ≤ dist i.val x.val), (1-r i)) =
        ∑ i ∈ D, (p i-r i) := by
      rw [← show (∑ i ∈ Finset.univ.filter
          (fun i : Cell N => (2:ℝ)^(j-l) ≤ dist i.val x.val), (p i-r i)) =
          ∑ i ∈ D, (p i-r i) from retain hr]
      exact Finset.sum_congr rfl fun i hi => by
        rw [hp.2.2 i (not_lt.mpr (hL.trans (Finset.mem_filter.mp hi).2)),Pi.one_apply]
    rw [he] at h₁
    unfold Marked.stay at ha
    unfold m
    linarith only [ha,h₁,hm]
  have hf : ∀ i, r i-s i ≤ 1-t i := fun i => sub_le_sub (hr1 i) (hts i)
  have h₂ := remove (center hx) ht1 ho Finset.univ (fun i => r i-s i) hf
  rw [retain hs] at h₂
  have h₂' : 2*m ≤ ∑ i ∈ D, (r i-s i) := by
    have he : Marked.stay Finset.univ s - Marked.stay Finset.univ r =
        ∑ i, (r i-s i) := by
      rw [Marked.stay,Marked.stay,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he] at hb
    unfold D m
    linarith only [hb,h₂]
  have hm' : m ≤ 2*m := by unfold m; linarith only [hm]
  refine ⟨h₁',hm'.trans h₂',?_⟩
  rw [sq]
  refine (mul_le_mul_of_nonneg_right h₁' hm).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hr.2.1 i))
  have hi' : dist i.val x.val < S := (Finset.mem_filter.mp hi).2.2
  have hd := remove (outer hx hS hi') ht1 ho D (fun b => r b-s b) hf
  have he : m ≤ ∑ b ∈ D.filter (fun b => (2:ℝ)^(j-l) ≤ dist b.val i.val), (r b-s b) := by
    change _ ≤ m + _ at hd
    linarith only [h₂',hd]
  simpa only [D,m,dist_comm i.val] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
