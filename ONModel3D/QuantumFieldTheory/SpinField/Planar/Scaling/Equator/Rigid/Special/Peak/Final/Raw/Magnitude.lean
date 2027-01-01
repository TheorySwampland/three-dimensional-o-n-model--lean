module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Pair
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the physical coefficient of the moving spatial
moment by the tangential speed at the center of the patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Source.Gate (Coefficient polynomial polynomial_zero safe safe_eq safe_pos coeff coeff_le
  factor factor_pos)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped ContDiff

namespace Angular

variable {P : Tile} {f g : Point 2 → ℝ} {n : ℕ}

def magnitude (P : Tile) :=
  P.speed^6*P.s*exp (-P.t)*‖P.center‖ / D P.s P.center

def factorAt (P : Tile) (i : Fin 3) (v : Point 2) :=
  exp (6*P.t) * J P.s (P.source v) P.u ^ 6 * (2*b P.t P.s (P.source v) i)

def multiplier (P : Tile) (x : Point 2) :=
  ((exp P.t * J P.s (P.source x) P.u)/P.speed)^6 /
    (2*Patch.first P x)

abbrev Data := Coefficient × Coefficient × ℝ × ℝ × ℝ

def core (i : Fin 3) (a : Data) (v : Point 2) :=
  a.2.2.1 * (polynomial a.1 v)^5 / (safe (polynomial a.2.1 v))^6 *
    (a.2.2.2.1 + a.2.2.2.2 * v i)

def data (P : Tile) (x : Point 2) (i : Fin 3) : Data :=
  (coeff P.s (P.source x) P.side,coeff (P.u*P.s) (P.source x) P.side,
    multiplier P x,P.source x i / ‖P.center‖,P.side / ‖P.center‖)

theorem core_regular (i : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (core i)) := by
  have hd : ContDiff ℝ ∞ (fun y : Data × Point 2 => safe (polynomial y.1.2.1 y.2)) :=
    safe_regular.comp (polynomial_regular.comp
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
  have hn : ContDiff ℝ ∞ (fun y : Data × Point 2 => y.1.2.2.1 * (polynomial y.1.1 y.2)^5) :=
    (by fun_prop : ContDiff ℝ ∞ (fun y : Data × Point 2 => y.1.2.2.1)).mul
      ((polynomial_regular.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).pow 5)
  have ha : ContDiff ℝ ∞ (fun y : Data × Point 2 => y.1.2.2.2.1 + y.1.2.2.2.2 * y.2 i) := by
    fun_prop
  exact (hn.div (hd.pow 6) (fun _ => (pow_pos (safe_pos _) _).ne')).mul ha

theorem factor_regular (P : Tile) (hs : 0 < P.s) (hu : 0 ≤ P.u) (i : Fin 3) :
    ContDiff ℝ ∞ (factorAt P i) := by
  have hh : ContDiff ℝ ∞ (fun v => Q P.s (P.source v)) :=
    contDiff_const.mul ((Equator.Quiet.Sphere.smooth_radius.div_const _).comp (source_smooth P))
  have hd : ContDiff ℝ ∞ (fun v => D P.s (P.source v)) := contDiff_const.add hh
  have hj : ContDiff ℝ ∞ (fun v => J P.s (P.source v) P.u) :=
    hd.div (contDiff_const.add (contDiff_const.mul hh))
      (fun _ => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu (Q_nonneg hs.le _))).ne')
  have hb : ContDiff ℝ ∞ (fun v => b P.t P.s (P.source v)) :=
    (contDiff_const.div (contDiff_const.mul hd)
      (fun _ => (mul_pos (by norm_num : (0:ℝ)<4) (D_pos hs.le _)).ne')).smul (source_smooth P)
  exact (contDiff_const.mul (hj.pow 6)).mul (contDiff_const.mul (contDiff_pi.mp hb i))

variable (e : Patch P B)
include e

theorem data_le (hx : ‖x‖ ≤ 1) (i : Fin 3) : ‖data P x i‖ ≤ 100 := by
  have hm := e.positive
  have ha := e.angle hx
  have hr : P.side ≤ ‖P.source x‖ := by linarith only [ha,hm]
  have hq : 4*P.side/‖P.source x‖ ≤ 100 := (div_le_iff₀ (hm.trans_le hr)).mpr
    (by linarith only [hr,hm])
  simp only [data,Prod.norm_def]
  refine max_le ((coeff_le e.curve.le hm hr).trans hq)
    (max_le ((coeff_le (mul_nonneg e.time.1 e.curve.le) hm hr).trans hq)
      (max_le ?_ (max_le ?_ ?_)))
  · have hp := e.fast
    have hh : (0:ℝ) < Patch.first P x := lt_of_lt_of_le (by norm_num) (e.inner hx).1.1
    have hv : 0 < exp P.t * J P.s (P.source x) P.u := mul_pos (exp_pos _)
      (J_pos e.curve.le _ e.time.1)
    rw [multiplier,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    have hl := pow_le_pow_left₀ (div_pos hv hp).le ((div_le_iff₀ hp).mpr (e.speed_le hx)) 6
    linarith only [hl,(e.inner hx).1.1]
  · rw [norm_div,Real.norm_of_nonneg e.centre.le,div_le_iff₀ e.centre]
    linarith only [norm_le_pi_norm (P.source x) i,e.near hx,e.centre]
  rw [norm_div,Real.norm_of_nonneg hm.le,Real.norm_of_nonneg e.centre.le,div_le_iff₀ e.centre]
  linarith only [hm,e.small]

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
