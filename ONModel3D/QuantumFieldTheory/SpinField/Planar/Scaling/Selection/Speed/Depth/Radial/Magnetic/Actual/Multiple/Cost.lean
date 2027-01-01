module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a number of steps before choosing its upper bound.
The terminal price depends only on the remaining displacement.
Intermediate prices are absorbed into the spatial tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Real Asymptotics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (span)
open Offset (gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant quadratic)
open scoped Topology Classical

variable {m d n M N B H J L h r a : ℕ} {c C δ ε : ℝ}

def rate (a J L : ℕ) := 2*(1+(limit J L:ℝ))^a*gain 1 L

theorem rate_bound (a J : ℕ) : Bound (rate a J) :=
  ((Bound.const (by norm_num : (0:ℝ) ≤ 2)).mul
    (((Bound.const zero_le_one).add (Bound.radius J)).pow a)).mul (Bound.rate 1)

theorem rate_pos (a J L : ℕ) : 0 ≤ rate a J L :=
  mul_nonneg (by positivity) (Offset.gain_pos ..).le

theorem terminal (a B J : ℕ) (hC : 0 < C) (hc : 0 < c) (δ : ℝ) :
    ∃ A : ℕ, ∀ᶠ L : ℕ in atTop, ∀ n ≤ limit B L, ∀ t ≥ A*L,
      C*rate a J L*(1+(n:ℝ))^(a+1)*exp (-(c*t)) ≤ gain (δ-1) L := by
  have hb := ((Bound.const hC.le).mul (rate_bound a J)).mul
    (((Bound.const zero_le_one).add (Bound.radius B)).pow (a+1))
  obtain ⟨ε,he⟩ := hb.discount (δ-1)
  obtain ⟨A,hA⟩ := exists_nat_ge (-ε/c)
  refine ⟨A,?_⟩
  filter_upwards [he] with L h n hn t ht
  have ht' : A*(L:ℝ) ≤ t := by exact_mod_cast ht
  have hp := mul_nonneg hC.le (rate_pos a J L)
  refine le_trans (mul_le_mul ?_ ?_ (exp_pos _).le (mul_nonneg hp (by positivity))) h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (Nat.cast_le.mpr hn)) _) hp
  apply exp_le_exp.mpr
  have h₁ := (div_le_iff₀ hc).mp hA
  linarith only [mul_le_mul_of_nonneg_left ht' hc.le,
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg L)]

theorem transition (a B J : ℕ) (hC : 0 < C) (hc : 0 < c) (δ : ℝ) :
    ∀ᶠ L : ℕ in atTop,
      2*(rate a J L*(1+(limit J L:ℝ))^a*
        (limit J L*(C*exp (-(c*limit (B+1) L))))) + 3*gain (δ-3) L ≤ gain (δ-2) L := by
  have hb := (((rate_bound a J).mul (((Bound.const zero_le_one).add (Bound.radius J)).pow a)).mul
    (Bound.radius J)).mul (Bound.const hC.le)
  filter_upwards [hb.pay hc (δ-3),square B,gain_later 5 (show δ-3 < δ-2 by linarith)]
    with L h hs he
  linarith only [h _ hs,he]

theorem sum_cost (D : ℕ) (δ : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ n ≤ D*L, gain (δ-1) L + n*gain (δ-2) L ≤ gain δ L := by
  filter_upwards [Offset.charge 1 1 ((D:ℝ)+1) (by positivity) (sub_lt_self δ one_pos)]
    with L h n hn
  refine le_trans ?_ (h L (Offset.room_base le_rfl le_rfl))
  have ht : (n:ℝ) ≤ D*(L:ℝ) := by exact_mod_cast hn
  rw [pow_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (gain_mono (show δ-2 ≤ δ-1 by linarith) L) (Nat.cast_nonneg n))).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [ht,Nat.cast_nonneg (α := ℝ) D,Nat.cast_nonneg (α := ℝ) L]) (Offset.gain_pos ..).le

theorem finish {n : ℕ} {f : ℕ → ℝ} (h : ∀ i < n, |f i-f (i+1)| ≤ C) :
    |f 0| ≤ |f n|+n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := h n (Nat.lt_succ_self _)
    rw [Nat.cast_succ]
    have ht := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    linarith only [ht,he,abs_sub_abs_le_abs_sub (f n) (f (n+1))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
