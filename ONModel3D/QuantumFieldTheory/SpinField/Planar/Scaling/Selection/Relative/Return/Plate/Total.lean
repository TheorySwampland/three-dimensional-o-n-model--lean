module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relative moments control the sum over smaller plates on one bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open NonGaussian NonGaussian.Bridge
open Current.Twist.Row.Label
open Current.Twist.Row.Aperture.Time (graph clear_small)
open Thermal.Length Thermal.Length.Arrival
open StatisticalMechanics.PhaseDiagram
open Critical (mem_box_norm)
open NonGaussian.Threshold (free_at_chi)
open NonGaussian.Qualification (amplitude_antitone)

private theorem first_bound {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) {q : I → ℝ} (hq : 0 ≤ q) (a b : I)
    {F : (I → ℝ) → ℝ} (hF : Continuous F) {A : ℝ} (hA : 0 < A)
    (hs : Chain.see G q a b (fun p => F p ^ 2) ≤ A * Chain.see G q a b F) :
    Chain.see G q a b F ≤ A * response G q a b := by
  have h : Chain.see G q a b (fun p => 2*A*F p) ≤
      Chain.see G q a b (fun p => A^2 + F p^2) :=
    Chain.see_mono G hq a b (continuous_const.mul hF)
    (continuous_const.add (hF.pow 2))
    (fun p _ _ => show 2*A*F p ≤ A^2 + F p^2 by nlinarith only [sq_nonneg (F p - A)])
  have hsum := Moment.see_add (F := fun _ => A^2) (H := fun p => F p^2)
    G a b hq continuous_const (hF.pow 2)
  rw [Chain.see_mul,hsum,Chain.see_const G hq] at h
  exact le_of_mul_le_mul_left (show A * Chain.see G q a b F ≤ A * (A * response G q a b) by
    nlinarith only [h,hs]) hA

private theorem unit_triple (r : ℕ) : unit (3*r) ≤ 9*unit r := by
  unfold unit
  refine (mul_le_mul_of_nonneg_left (amplitude_antitone free_at_chi
    (show r ≤ 3*r from by omega)) (sq_nonneg (((3*r:ℕ):ℝ)))).trans_eq ?_
  push_cast
  ring

/-- The relative second moment persists after summing smaller
translated plates with the corresponding quadratic weight. -/
theorem total :
    ∃ L : ℕ, 12 ≤ L ∧ ∃ D : ℝ, 0 < D ∧ ∀ t r : ℕ, 1 ≤ t → t ≤ r →
      ∀ (N : ℕ) (w : Site) (q : ↥(box N) → ℝ), Linear.Clear q w (L*r) →
      ∀ a b : ↥(box N),
        let T := fun l z => clock q (plate l z) (place N w)
        let E := Chain.see (graph N) q a b
        E (fun p => T r 0 p ^ 2) ≤ D * unit r * E (T r 0) ∧
          E (fun p => ∑ c ∈ plate (2*r) 0, T t c p ^ 2) ≤
            441*D^2*(t:ℝ)^2 * unit t * unit r * response (graph N) q a b := by
  obtain ⟨L,hL,D,hD,hrel⟩ := relative
  refine ⟨3*L,by omega,D,hD,?_⟩
  intro t r ht htr N w q hq a b T E
  have hr : 1 ≤ r := ht.trans htr
  have hr₃ : 1 ≤ 3*r := by omega
  have hc : ∀ l z, Continuous (T l z) :=
    fun l z => continuous_clock q (plate l z) (place N w)
  have hd (l : ℕ) (hl : 1 ≤ l) : 0 < D * unit l := mul_pos hD (unit_pos hl)
  have ha : Linear.Clear q (w+0) (L*r) := by
    simpa only [add_zero] using clear_small hq (Nat.mul_le_mul_right r (show L ≤ 3*L by omega))
  have hb : Linear.Clear q (w+0) (L*(3*r)) := by
    simpa only [add_zero,show (3*L)*r = L*(3*r) by ac_rfl] using hq
  refine ⟨hrel r hr N w 0 q ha a b,?_⟩
  have hsmall (c : Site) (hmem : c ∈ plate (2*r) 0) : Linear.Clear q (w+c) (L*t) := by
    have hn : ‖c‖ ≤ (((3*(2*r):ℕ)):ℝ) := by
      simpa only [sub_zero] using mem_box_norm.mp (mem_plate.mp hmem).1
    have hnear : 3*(2*r) ≤ L*r := calc
      3*(2*r) = 6*r := by omega
      _ ≤ L*r := Nat.mul_le_mul_right r (by omega)
    refine hq.shift ((add_le_add (hn.trans (Nat.cast_le.mpr hnear))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left L htr))).trans ?_)
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) r)]
  have hlarge : E (T (3*r) 0) ≤ 9*D*unit r*response (graph N) q a b :=
    (first_bound (graph N) hq.nonneg a b (hc _ _) (hd _ hr₃)
      (hrel (3*r) hr₃ N w 0 q hb a b)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (unit_triple r) hD.le)
        (response_nonneg (graph N) q a b)).trans_eq (by ring))
  have hpoint (p : ↥(box N) → ℝ) (hp : p ≤ q) :
      (∑ c ∈ plate (2*r) 0, T t c p) ≤ 49*(t:ℝ)^2*T (3*r) 0 p :=
    sum_dwell_le (w := fun u => q (place N w u) - p (place N w u))
      (fun u => sub_nonneg.mpr (hp (place N w u))) ht htr
  have hsum : Chain.see (graph N) q a b (fun p => ∑ c ∈ plate (2*r) 0, T t c p) ≤
      Chain.see (graph N) q a b (fun p => 49*(t:ℝ)^2*T (3*r) 0 p) :=
    Chain.see_mono (graph N) hq.nonneg a b
    (continuous_finsetSum (plate (2*r) 0) fun c _ => hc t c)
    (continuous_const.mul (hc (3*r) 0)) (fun p _ hp => hpoint p hp)
  rw [Chain.see_sum (graph N) hq.nonneg a b _ (hc t),Chain.see_mul] at hsum
  calc
    E (fun p => ∑ c ∈ plate (2*r) 0, T t c p ^ 2) =
        ∑ c ∈ plate (2*r) 0, E (fun p => T t c p ^ 2) :=
      Chain.see_sum (graph N) hq.nonneg a b _ fun c => (hc t c).pow 2
    _ ≤ ∑ c ∈ plate (2*r) 0, D*unit t*E (T t c) :=
      Finset.sum_le_sum fun c hmem => hrel t ht N w c q (hsmall c hmem) a b
    _ = D*unit t * ∑ c ∈ plate (2*r) 0, E (T t c) := by rw [Finset.mul_sum]
    _ ≤ D*unit t * (49*(t:ℝ)^2 * E (T (3*r) 0)) :=
      mul_le_mul_of_nonneg_left hsum (hd t ht).le
    _ ≤ D*unit t * (49*(t:ℝ)^2 * (9*D*unit r*response (graph N) q a b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlarge (by positivity)) (hd t ht).le
    _ = 441*D^2*(t:ℝ)^2 * unit t * unit r * response (graph N) q a b := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
