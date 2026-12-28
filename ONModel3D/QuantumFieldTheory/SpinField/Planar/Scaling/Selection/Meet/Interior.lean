module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite bootstrap on nested windows for the actual potential and
cylinder expansion. Source bounds and the inverse estimate are separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

variable {ι J K : Type*} {l : Filter ι} {a : ι → ℝ} {m : ℕ}
    {d : J → ι → ℝ} {r : K → ι → ℝ}

/-- Exponential weights are measured in units of log(e/a). -/
def rate (a : ι → ℝ) (b : ℝ) (s : ι) := exp (-b * window a s)

theorem rate_mono (ha : PositiveScale l a) {b c : ℝ} (h : b ≤ c) :
    rate a c =O[l] rate a b := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [ha.large] with s hs
  rw [rate, rate, Real.norm_of_nonneg (exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (zero_le_one.trans hs))

theorem rate_mul (a : ι → ℝ) (b c : ℝ) (s : ι) :
    rate a b s * rate a c s = rate a (b+c) s := by
  rw [rate, rate, rate, neg_add, add_mul, Real.exp_add]

/-- Two estimates on the linearized system, with arbitrarily many
auxiliary norms. Index J includes the inner window and the requested
seminorm. K indexes source norms on larger fixed windows. The source
contains an additional small factor in each nonlinear difference. -/
structure Interior (l : Filter ι) (a : ι → ℝ) (m : ℕ)
    (d : J → ι → ℝ) (r : K → ι → ℝ) : Prop where
  coarse : ∀ j, d j =O[l] fun _ => (1:ℝ)
  solve : ∀ j, ∃ k, d j =O[l] fun s =>
    rate a (-1/8) s * (‖r k s‖ + rate a (m+1) s)
  source : ∀ k, ∃ j, r k =O[l] fun s =>
    rate a (3/4) s * ‖d j s‖ + rate a (m+1/2) s

theorem Interior.improve (h : Interior l a m d r) (ha : PositiveScale l a)
    {β : ℝ} (hβ : β + 1/2 ≤ m) (hd : ∀ j, d j =O[l] rate a β) :
    ∀ i, d i =O[l] rate a (β + 1/2) := by
  intro i
  obtain ⟨k, hi⟩ := h.solve i
  obtain ⟨j, hk⟩ := h.source k
  have hr := ((isBigO_refl (rate a (3/4)) l).mul (hd j).norm_left).congr_right
    (rate_mul a (3/4) β)
  have hr' := hk.trans (hr.add (rate_mono ha (by linarith only [hβ])))
  have hb : (fun s => ‖r k s‖ + rate a (m+1) s) =O[l] rate a (3/4+β) :=
    hr'.norm_left.add (rate_mono ha (by linarith only [hβ]))
  have hall := ((isBigO_refl (rate a (-1/8)) l).mul hb).congr_right
    (rate_mul a (-1/8) (3/4+β))
  exact hi.trans (hall.trans (rate_mono ha (by linarith)))

/-- Use only finitely many interior estimates for each given final
degree. The constant and the width of the largest window may depend
on that degree. -/
theorem Interior.bound (h : Interior l a m d r) (ha : PositiveScale l a) (j : J) :
    d j =O[l] fun s => a s ^ m := by
  have hs (n : ℕ) (hn : n ≤ 2*m) : ∀ i, d i =O[l] rate a (n / 2 : ℝ) := by
    induction n with
    | zero =>
      intro i
      exact (h.coarse i).congr_right fun s => by simp [rate]
    | succ n ih =>
      rw [Nat.cast_succ, add_div]
      apply h.improve ha _ (ih (by omega))
      have ht : (n:ℝ) + 1 ≤ 2 * m := by exact_mod_cast hn
      linarith only [ht]
  have hm : ((2*m:ℕ) : ℝ) / 2 = m := by push_cast; ring
  have hj := hs (2*m) le_rfl j
  rw [hm] at hj
  exact hj.trans (ha.exponent m (Eventually.of_forall fun _ => le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
