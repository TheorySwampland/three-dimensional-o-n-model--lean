module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Fixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the strong estimate to the thin trial and pass it through the stationary limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Filter Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Classical Topology

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {f : ∀ k, Word A k → ℝ}
    {M C₀ L₀ L m n r R k : ℕ} {K c : ℝ}

/-- One constant bounds the minimum local radius, the minimum global radius,
and the coefficient in the final probability estimate. -/
def allowance (M C₀ : ℕ) (K : ℝ) : ℝ := max (max M (C₀:ℝ)) (max 1 K)

theorem allowance_one (M C₀ : ℕ) (K : ℝ) : 1 ≤ allowance M C₀ K :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem allowance_pos (M C₀ : ℕ) (K : ℝ) : 0 < allowance M C₀ K :=
  zero_lt_one.trans_le (allowance_one _ _ _)

theorem allowance_error (M C₀ L R k : ℕ) (K c : ℝ) :
    K*(1+(R:ℝ))^k*Real.exp (-(c*L)) ≤
    (allowance M C₀ K*(1+(R:ℝ))^k*Real.exp (-(c/2*L)))^2 := by
  have ht : K ≤ allowance M C₀ K := (le_max_right _ _).trans (le_max_right _ _)
  have hw : 1 ≤ (1+(R:ℝ))^k := one_le_pow₀ (by simp)
  have hc := one_le_mul_of_one_le_of_one_le (allowance_one M C₀ K) hw
  rw [mul_pow _ (Real.exp _),sq (Real.exp _),← Real.exp_add,
    show -(c/2*(L:ℝ)) + -(c/2*L) = -(c*L) by ring]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right ht (zero_le_one.trans hw)).trans
      (le_self_pow₀ hc two_ne_zero)) (Real.exp_pos _).le

theorem Whole.trial (h : Whole p f M C₀ L₀ K k c) (hh : Homogeneous p)
    (hp : ∀ S x, 0 < entries p S x) (hM : 3 ≤ M) (hL : 1 ≤ L) (ht : L₀ ≤ L)
    (hm : allowance M C₀ K*(L:ℝ)^4 ≤ m) (hn : r+2*m+2*L ≤ n) (hr : n+m ≤ R) :
    Reflect.Trial p f (3*L) m r n R (allowance M C₀ K*(1+(R:ℝ))^k*Real.exp (-(c/2*L))) := by
  have hs (a : ℕ) (ha : (a:ℝ) ≤ allowance M C₀ K) : a*L^4 ≤ m := by
    exact_mod_cast (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (L:ℝ)^4)).trans hm
  have hw := hs M ((le_max_left _ _).trans (le_max_left _ _))
  have hb := hs C₀ ((le_max_right _ _).trans (le_max_left _ _))
  have hu : 3*L ≤ m := (Nat.mul_le_mul hM (le_self_pow₀ hL (by decide : 4 ≠ 0))).trans hw
  have hpos := allowance_pos M C₀ K
  exact ((h L ht R (by omega)).thin hh hp hw hu hn hr).trial (by positivity)
    (allowance_error M C₀ L R k K c)

theorem Whole.profile (h : Whole p f M C₀ L₀ K k c) (hh : Homogeneous p)
    (hp : ∀ S x, 0 < entries p S x) (hM : 3 ≤ M) :
    Profile p f (allowance M C₀ K) k (c/2) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop L₀] with L hL ht m r n R hm hn hr
  exact h.trial hh hp hM hL ht hm hn hr

theorem profile_limit {ι : Type*} {l : Filter ι} [l.NeBot] {q : ι → Letters A}
    {g : ι → ∀ k, Word A k → ℝ}
    (hw : Words l q p) (hp : ∀ S x, 0 < entries p S x)
    (hf : ∀ s y, Tendsto (fun i => g i s y) l (𝓝 (f s y)))
    (hh : ∀ᶠ i in l, Homogeneous (q i)) (hq : ∀ᶠ i in l, ∀ S x, 0 < entries (q i) S x)
    (hM : 3 ≤ M) (h : ∀ᶠ i in l, Whole (q i) (g i) M C₀ L₀ K k c) :
    Profile p f (allowance M C₀ K) k (c/2) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop L₀] with L hL ht m r n R hm hn hr
  apply Passage.trial hw hp hf
  filter_upwards [hh,hq,h] with i hi hi' hi''
  exact hi''.trial hi hi' hM hL ht hm hn hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
