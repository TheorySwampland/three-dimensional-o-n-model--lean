module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Young
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Definition

/-! Read the original marked words in both time directions. The one-sided square inequality charges only words that visit the selected finite set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Record.Contact (Leg Return markedWord spendAt)
open NonGaussian.Threshold (betaChi_pos)
open Chosen (graph)
open scoped ENNReal Classical

variable {N : ℕ} {r H : ℝ}

def selected (N : ℕ) (r H : ℝ) (e : Site × Site) (x : Site) : ℝ≥0∞ :=
  if h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N then
    ∑' w : List ↥(box N), (tally ⟨x,h.2.2⟩ (history x r H) w : ℝ≥0∞) *
      atom (graph N) ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩ w [⟨x,h.2.2⟩]
  else 0

def twice (N : ℕ) (r H : ℝ) (e : Site × Site) (x y : Site) : ℝ≥0∞ :=
  if h : x ∈ box N ∧ y ∈ box N ∧ e.1 ∈ box N ∧ e.2 ∈ box N then
    ∑' w : List ↥(box N), (ordered ⟨x,h.1⟩ ⟨y,h.2.1⟩ (history y r H) w : ℝ≥0∞) *
      atom (graph N) ⟨e.1,h.2.2.1⟩ ⟨e.2,h.2.2.2⟩ w [⟨x,h.1⟩,⟨y,h.2.1⟩]
  else 0

def touches (N : ℕ) (e : Site × Site) (T : Finset Site) :=
  ∑' w : List ↥(box N), if ∃ i ∈ w, i.val ∈ T then
    Scaling.Record.Contact.word betaChi_pos.le N e w else 0

theorem reverse (hr : 0 ≤ r) (hH : r < H) (N : ℕ) (e : Site × Site) (x : Site) :
    (∑' w : List ↥(box N), if Return x r H (e,w) then markedWord N e x w else 0) ≤
      selected N r H e x + selected N r H e.swap x := by
  by_cases h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N
  · have h' : e.swap.1 ∈ box N ∧ e.swap.2 ∈ box N ∧ x ∈ box N := ⟨h.2.1,h.1,h.2.2⟩
    rw [selected,selected,dite_eq_left h,dite_eq_left h']
    conv_rhs => rhs; rw [← (List.reverse_involutive.toPerm _).tsum_eq]
    rw [← tsum_add]
    refine tsum_le_tsum fun w => ?_
    split
    · rename_i hw
      let i : ↥(box N) := ⟨x,h.2.2⟩
      let a : ↥(box N) := ⟨e.1,h.1⟩
      let b : ↥(box N) := ⟨e.2,h.2.1⟩
      rw [markedWord,dite_eq_left h]
      change Marked.read (graph N) 1 a b (spendAt i) w ≤
        (tally i (history x r H) w:ℝ≥0∞) * atom (graph N) a b w [i] +
        (tally i (history x r H) w.reverse:ℝ≥0∞) * atom (graph N) b a w.reverse [i]
      rw [marked_atom,atom_reverse,← add_mul,← Nat.cast_add]
      exact mul_le_mul_left (Nat.cast_le.mpr (directed (x := i) hr hH hw)) _
    exact zero_le
  simp [markedWord,h]

theorem test_sum {I : Type} {T : Finset I} {U : Type} (f : I → U → ℝ≥0∞) :
    (∑ x ∈ T, ∑' w, f x w) = ∑' w, ∑ x ∈ T, f x w :=
  (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm

private theorem tally_eq_zero {I : Type} [DecidableEq I] {x : I} {w : List I}
    (P : List I → Prop) (hh : x ∉ w) : tally x P w = 0 :=
  Nat.eq_zero_of_le_zero ((tally_le ..).trans (List.count_eq_zero.mpr hh).le)

theorem price (d : ℝ≥0∞) (r H : ℝ) (N : ℕ) (e : Site × Site)
    (T : Finset Site) (hT : T ⊆ box N) :
    d * (∑ x ∈ T, selected N r H e x) ≤
      2 * (d^2 * touches N e T + 2 * ∑ x ∈ T, ∑ y ∈ T, twice N r H e x y) := by
  by_cases he : e.1 ∈ box N ∧ e.2 ∈ box N
  · let a : ↥(box N) := ⟨e.1,he.1⟩
    let b : ↥(box N) := ⟨e.2,he.2⟩
    let P : Site → ↥(box N) :=
      fun x => if h : x ∈ box N then ⟨x,h⟩ else ⟨0,by simp [Critical.mem_box_norm]⟩
    have hp (x) (hx : x ∈ T) : (P x).val = x := by simp [P,hT hx]
    have hi : Set.InjOn P T := fun x hx y hy h =>
      (hp x hx).symm.trans ((congrArg Subtype.val h).trans (hp y hy))
    let A (i : ↥(box N)) := history (N := N) i.val r H
    let J := T.image P
    have h₁ : (∑ x ∈ T, selected N r H e x) =
        ∑' w, ∑ x ∈ J, tally x (A x) w * atom (graph N) a b w [x] := by
      rw [← test_sum]
      unfold J
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N := ⟨he.1,he.2,hT hx⟩
      simp only [selected,a,b,A,P,dite_eq_left (hT hx),dite_eq_left h]
    have h₂ : (∑ x ∈ T, ∑ y ∈ T, twice N r H e x y) =
        ∑' w, ∑ x ∈ J, ∑ y ∈ J, ordered x y (A y) w * atom (graph N) a b w [x,y] := by
      rw [← test_sum]
      unfold J
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← test_sum,Finset.sum_image hi]
      refine Finset.sum_congr rfl fun y hy => ?_
      have h : x ∈ box N ∧ y ∈ box N ∧ e.1 ∈ box N ∧ e.2 ∈ box N :=
        ⟨hT hx,hT hy,he⟩
      simp only [twice,a,b,A,P,dite_eq_left (hT hx),dite_eq_left (hT hy),dite_eq_left h]
    rw [h₁,h₂,touches,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left,← tsum_add,← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun w => ?_
    by_cases hw : ∃ i ∈ w, i.val ∈ T
    · rw [ite_eq_left hw,Scaling.Record.Contact.word,dite_eq_left he]
      exact ordered_bound (graph N) a b w J A d
    have hz (i) (hi : i ∈ J) : tally i (A i) w = 0 := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      have hh : P x ∉ w := fun h => hw ⟨P x,h,(hp x hx).symm ▸ hx⟩
      exact tally_eq_zero _ hh
    rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi,Nat.cast_zero,zero_mul]),mul_zero]
    exact zero_le
  have hz (x) : selected N r H e x = 0 := by
    unfold selected
    exact dite_eq_right fun h => he ⟨h.1,h.2.1⟩
  simp [hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
