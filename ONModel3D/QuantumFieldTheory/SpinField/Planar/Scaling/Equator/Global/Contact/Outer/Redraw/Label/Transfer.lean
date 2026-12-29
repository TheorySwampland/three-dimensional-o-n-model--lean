module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
import Mathlib.Tactic.Linarith

/-! # Transport of a fixed finite two-label test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open MeasureTheory Filter Recovery.Separation.Transfer
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def flag {D : Type*} [DecidableEq D] (i x : D) : ℝ :=
  if x = i then 1 else 0

theorem eval_expand (g : A × B → ℝ) (a : A) (b : B) :
    g (a,b) = ∑ i, ∑ j, g (i,j) * (flag i a * flag j b) := by
  symm
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [flag,ite_true,mul_one]
    · intro j _ hj
      simp only [flag,Ne.symm hj,ite_false,mul_zero]
    · simp
  · intro i _ hi
    simp only [flag,Ne.symm hi,ite_false,zero_mul,mul_zero,Finset.sum_const_zero]
  · simp

private theorem vanishes_scale {F : ℕ → Ξ → ℝ} (h : Vanishes ρ F) (c : ℝ) :
    Vanishes ρ (fun n x => c * F n x) := by
  refine ⟨fun n => (h.1 n).const_mul c,?_⟩
  simpa only [abs_mul,integral_const_mul,mul_zero] using h.2.const_mul |c|

private theorem vanishes_sum {K : Type*} (s : Finset K) {F : K → ℕ → Ξ → ℝ}
    (h : ∀ k ∈ s, Vanishes ρ (F k)) : Vanishes ρ (fun n x => ∑ k ∈ s, F k n x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Vanishes]
  | insert k s hk ih =>
    have h₁ := h k (Finset.mem_insert_self _ _)
    have h₂ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hk] using h₁.add h₂

theorem label_vanishes {a : Ξ → A} {b : Ξ → B} {P : ℕ → Ξ → A} {Q : ℕ → Ξ → B}
    (ha : ∀ i, Square ρ (fun n x => flag i (P n x)) (fun x => flag i (a x)))
    (hb : ∀ j, Square ρ (fun n x => flag j (Q n x)) (fun x => flag j (b x)))
    (g : A × B → ℝ) :
    Vanishes ρ (fun n x => g (P n x,Q n x) - g (a x,b x)) := by
  have hterm (i : A) (j : B) :
      Vanishes ρ (fun n x => g (i,j) *
        (flag i (P n x) * flag j (Q n x) - flag i (a x) * flag j (b x))) :=
    vanishes_scale ((ha i).product (hb j)) (g (i,j))
  have hs := vanishes_sum Finset.univ (fun i _ => vanishes_sum Finset.univ (fun j _ => hterm i j))
  convert hs using 1
  funext n x
  rw [eval_expand g (P n x) _, eval_expand g (a x) _, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm

/-- An independently transported finite label on each side preserves
a strict mean absolute approximation of the limiting entry. -/
theorem eventually_label_error [IsFiniteMeasure ρ]
    {a : Ξ → A} {b : Ξ → B} {P : ℕ → Ξ → A} {Q : ℕ → Ξ → B}
    {H : Ξ → ℝ} {Hn : ℕ → Ξ → ℝ} (hH : Square ρ Hn H)
    (ha : ∀ i, Square ρ (fun n x => flag i (P n x)) (fun x => flag i (a x)))
    (hb : ∀ j, Square ρ (fun n x => flag j (Q n x)) (fun x => flag j (b x)))
    (g : A × B → ℝ) (hint : Integrable (fun x => H x - g (a x,b x)) ρ)
    {ε : ℝ} (hε : (∫ x, |H x - g (a x,b x)| ∂ρ) < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ x, |Hn n x - g (P n x,Q n x)| ∂ρ) < ε := by
  let δ := ε - ∫ x, |H x - g (a x,b x)| ∂ρ
  have hδ : 0 < δ := sub_pos.mpr hε
  have hP := hH.vanishes
  have hQ := label_vanishes ha hb g
  filter_upwards [hP.2.eventually_lt_const (half_pos hδ), hQ.2.eventually_lt_const (half_pos hδ)]
    with n hn₁ hn₂
  have hi : Integrable (fun x => Hn n x - g (P n x,Q n x)) ρ := by
    convert ((hP.1 n).add hint).sub (hQ.1 n) using 1
    funext x
    change Hn n x - g (P n x,Q n x) =
      (Hn n x - H x) + (H x - g (a x,b x)) - (g (P n x,Q n x) - g (a x,b x))
    abel
  have h := integral_mono hi.abs (((hP.1 n).abs.add hint.abs).add (hQ.1 n).abs) fun x =>
    (abs_sub_le (Hn n x) (g (a x,b x)) (g (P n x,Q n x))).trans
      (add_le_add (abs_sub_le _ (H x) _) (le_of_eq (abs_sub_comm _ _)))
  rw [integral_add' ((hP.1 n).abs.add hint.abs) (hQ.1 n).abs, integral_add' (hP.1 n).abs hint.abs] at h
  unfold δ at hn₁ hn₂
  linarith only [h,hn₁,hn₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
