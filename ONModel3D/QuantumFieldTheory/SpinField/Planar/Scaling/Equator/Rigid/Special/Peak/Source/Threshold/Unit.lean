module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform controls on the reference chart and on the inverse
sensor width over a compact angular family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

open Final.Raw.Profile (span)
open Final.Moment (depth)

def large (K : ℝ) := exp 1 * (1+K^3)

theorem large_le (hK : 1 ≤ K) : K ≤ large K := by
  have hh := zero_lt_one.trans_le hK
  exact (le_self_pow₀ hK (by norm_num : (3:ℕ) ≠ 0)).trans
    ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp zero_le_one)))

def center (t s u : ℝ) (x : Point 2) :=
  (Gate.scale t s u x)⁻¹ • moving t s x u

structure Local (K B ρ L : ℝ) (c q : Point 2) : Prop where
  unit : B ∈ Icc K⁻¹ K
  narrow : K⁻¹ ≤ ρ
  span : L ≤ K
  origin : ‖c‖ ≤ K
  mark : ‖q‖ ≤ K

variable {m : ℝ}

theorem local_data (e : Bench K t s u x) (a : Side K A)
    (hh : h ∈ Ioc (0:ℝ) (min A (1/100))) (hm : log (large K) ≤ m) :
    let B := Gate.scale t s u x
    let c := Gate.origin s u x
    let q := center t s u x
    Range B (Gate.width s) (span s) c q m ∧
      Local (large K) B (Gate.width s) (span s) c q ∧
      Shape B (Gate.width s) (span s) c (lengthLog t s x u) := by
  intro B c q
  let P := patch A t s u h x
  have hp : Patch P B := e.patch a hh
  have hb : P.Band K := ⟨e.high,e.time,e.curve,e.location.2⟩
  have hx : P.source 0 = x := by simp [Tile.source,P,patch]
  have hq : Patch.mark P B = q := by
    rw [Patch.mark,Tile.sample,hx]
    rfl
  have hs := Final.Raw.Profile.shape hp (by simp : ‖(0:Point 2)‖ ≤ 1) rfl
  rw [hx] at hs
  have hr := hb.range hp rfl hm
  have he := hb.sample_depth hp rfl
  rw [hq] at hr he
  have hv := e.positive
  have hi := (inv_le_inv₀ (hv.trans_le (large_le e.high)) hv).mpr (large_le e.high)
  have hl : 1+K^2 ≤ large K := (add_le_add_right
      (pow_le_pow_right₀ e.high (by decide : 2 ≤ 3)) 1).trans
    (le_mul_of_one_le_left (by positivity) (one_le_exp zero_le_one))
  have hd (y : Point 2) (hy : depth y ≤ 1+K^2) : ‖y‖ ≤ large K :=
    (le_add_of_nonneg_left zero_le_one).trans (hy.trans hl)
  exact ⟨hr,⟨⟨hi.trans e.scale.1,hb.scale_upper⟩,hi.trans hb.width_bounds.1,
    hb.span_le.trans ((le_add_of_nonneg_left zero_le_one).trans hl),
    hd _ (hb.source_depth hp),hd _ he⟩,hs⟩

def limit (K h : ℝ) := h⁻¹ * ((1+K^3)^2*K)

theorem limit_pos (hK : 1 ≤ K) (hh : 0 < h) : 0 < limit K h := by
  have := zero_lt_one.trans_le hK
  unfold limit
  positivity

theorem limit_le (e : Bench K t s u x) (hh : 0 < h) :
    (h*breadth t s x u)⁻¹ ≤ limit K h := by
  have hp := e.positive
  have hu := e.motion.1
  have hs : slot (atPoint s x) u ≤ 1+K^3 := by
    rw [slot,quadratic_atPoint e.curvature.le]
    apply add_le_add_right
    refine (mul_le_of_le_one_left (Q_nonneg e.curvature.le _) e.motion.2).trans ?_
    exact (mul_le_mul e.curve.2 ((quadratic_norm _).trans
      (pow_le_pow_left₀ (norm_nonneg _) e.location.2 2)) (quadratic_nonneg x) hp.le).trans_eq (by ring)
  have hd := one_le_mul_of_one_le_of_one_le (one_le_exp e.time.1) e.dilation.1
  rw [mul_inv,breadth,inv_div,chartScale,exp_shiftTime _ e.curvature.le,div_div_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hh).le
  exact (div_le_self (by positivity) hd).trans (mul_le_mul
    (pow_le_pow_left₀ (slot_pos _ hu).le hs 2) (sqrt_bounds e.high e.curve).2
      (sqrt_nonneg _) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
