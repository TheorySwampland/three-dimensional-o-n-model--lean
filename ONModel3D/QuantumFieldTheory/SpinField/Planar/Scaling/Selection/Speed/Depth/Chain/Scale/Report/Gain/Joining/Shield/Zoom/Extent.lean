module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Travel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Old reservations use their own supports. Only actual attachments
introduce new displacements or enlarged neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Shield.Lattice (Space)
open Frontier.Letter (Forest Length)

variable {M : Type} {F : Forest M} {a : ℕ → ℕ} {L n j J : ℕ}
    {r b C : ℝ} {x : Space} {e : M}

def extent (L : ℕ) (C r b : ℝ) (A J : ℕ) :=
  (2*C+(L:ℝ)^2) * (1+(A:ℝ)) * (r*b^J)

def footprint (h : Length F a L) (n : ℕ) (x : Space) (C r : ℝ) (y : Space) :=
  dist y x ≤ C*r ∨
    ∃ m ∈ F.past n, dist y (F.pos m) ≤ C*h.scale (F.birth m)

theorem extent_bound (h : Length F a L) (hr : 0 < r) (hb : 1 ≤ b) (hc : 0 ≤ C)
    (hu : ∀ j < n, h.scale j ≤ r*b^j)
    (hj : ∀ j < n, 0 < a j → j ≤ J)
    (hx : ∀ m, F.birth m < n → m ∉ F.event → dist (F.pos m) x ≤ C*r)
    {y : Space} (hy : footprint h n x C r y) :
    dist y x ≤ extent L C r b (∑ j ∈ range n, a j) J := by
  have hh := move h hr hb hu hj
  have hk : C*r ≤ C*(r*b^J) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le (one_le_pow₀ hb)) hc
  have ht : dist y x ≤ 2*C*(r*b^J) + F.total n := by
    rcases hy with hy|⟨m,hm,hy⟩
    · linarith only [hy,hk,F.total_nonneg n,mul_nonneg hc hr.le]
    obtain ⟨he,hn⟩ := mem_filter.mp hm
    have ha : 0 < a (F.birth m) := by
      have hm : m ∈ F.present (F.birth m) := mem_filter.mpr ⟨he,rfl⟩
      have hp := (card_pos.mpr ⟨m,hm⟩).trans_le (h.count (F.birth m))
      exact Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hp; omega
    have h₁ := hy.trans (mul_le_mul_of_nonneg_left ((hu _ hn).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (hj _ hn ha)) hr.le)) hc)
    linarith only [h₁,hk,travel hx hn,dist_triangle y (F.pos m) x]
  refine ht.trans ((add_le_add le_rfl hh).trans ?_)
  rw [extent,Nat.cast_sum,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hv : 0 ≤ ∑ j ∈ range n, (a j:ℝ) := by positivity
  linarith only [sq_nonneg (L:ℝ),mul_nonneg hc hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
