module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Ring

/-! Calculus of arbitrarily small losses on fixed multiples of
the logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ}

theorem rate_pow (a : ι → ℝ) (t : ℝ) (n : ℕ) (s : ι) :
    rate a t s ^ n = rate a (t * n) s := by
  rw [rate, rate, ← Real.exp_natCast_mul]
  exact congrArg Real.exp (by ring)

theorem rate_unit (a : ι → ℝ) (s : ι) : rate a 0 s = 1 := by simp [rate]

theorem rate_pos (a : ι → ℝ) (t : ℝ) (s : ι) : 0 < rate a t s := Real.exp_pos _

theorem scale_rate (ha : PositiveScale l a) : a =O[l] rate a 1 := by
  apply IsBigO.of_bound (exp 1)
  filter_upwards [ha.pos] with s hs
  rw [Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (rate_pos _ _ _).le,
    rate, ← Real.exp_add, window, show 1 + -1 * (1 - log (a s)) = log (a s) from by ring,
    Real.exp_log hs]

theorem rate_small (ha : PositiveScale l a) {t : ℝ} (ht : 0 < t) :
    Tendsto (rate a t) l (𝓝 0) := by
  have hw : Tendsto (window a) l atTop := ha.window_top
  exact Real.tendsto_exp_atBot.comp (hw.const_mul_atTop_of_neg (neg_neg_of_pos ht))

/-- Arbitrarily small exponential growth in the logarithmic window,
at each prescribed finite degree. -/
def Slow {F : Type*} [NormedAddCommGroup F] (l : Filter ι) (a : ι → ℝ) (f : ι → F) : Prop :=
  ∀ δ > (0:ℝ), f =O[l] rate a (-δ)

variable {F : Type*} [NormedAddCommGroup F] {f : ι → F} {x y : ι → ℝ}

theorem Slow.norm (h : Slow l a f) : Slow l a (fun s => ‖f s‖) :=
  fun ε he => (h ε he).norm_left

theorem Slow.mul (hx : Slow l a x) (hy : Slow l a y) : Slow l a (fun s => x s * y s) := by
  intro δ hd
  refine ((hx _ (half_pos hd)).mul (hy _ (half_pos hd))).congr_right fun s => ?_
  rw [rate_mul, show -(δ/2) + -(δ/2) = -δ by ring]

theorem slow_prod {J : Type*} {z : J → ι → ℝ} {S : Finset J} (ha : PositiveScale l a)
    (h : ∀ j ∈ S, Slow l a (z j)) : Slow l a (fun s => ∏ j ∈ S, z j s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro δ hd
    simp only [prod_empty]
    exact (rate_mono ha (neg_nonpos.mpr hd.le)).congr_left (rate_unit a)
  | @insert j S hj ih =>
    simp only [prod_insert hj]
    exact (h j (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem slow_of_bound (ha : PositiveScale l a) (h : f =O[l] fun _ => (1:ℝ)) :
    Slow l a f := by
  intro δ hd
  exact h.trans ((rate_mono ha (neg_nonpos.mpr hd.le)).congr_left (rate_unit a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
