module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Line
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Represent the coefficient divided by curvature, including the
dyadic cutoff, on a fixed parameter box. The moving point is
normalized by the annulus radius before taking derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open Equator.Quiet.Profile.Insertion (cut cut_smooth)
open Source.Gate (safe safe_eq safe_pos)
open scoped ContDiff

namespace Amplitude

abbrev Input := (ℝ × ℝ) × (Point 2 × ℝ) × (Point 2 × ℝ) × ℝ

def data (d : Data) (u R ℓ : ℝ) (x v : Point 2) : Input :=
  ((d.t,u),(R⁻¹ • x,side R/R),(v,R/ℓ),d.s*ℓ^2)

def point (c : Input) (z : Point 2) :=
  c.2.1.1 + c.2.1.2 • (c.2.2.1.1+z)

def profile (i : Fin 3) (c : Input) (z : Point 2) :=
  let y := point c z
  let w := c.2.2.1.2 • y
  cut (1/32) (c.2.2.1.1+z) * Angular.shell 1 y * exp (5*c.1.1) *
    safe (D c.2.2.2 w)^5 / safe (D (c.1.2*c.2.2.2) w)^6 * (y i / 2)

theorem regular (i : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (profile i)) := by
  have hh : ContDiff ℝ ∞ (fun v : Input × Point 2 => point v.1 v.2) := by
    unfold point
    fun_prop
  have hw : ContDiff ℝ ∞ (fun v : Input × Point 2 => v.1.2.2.1.2 • point v.1 v.2) := by
    fun_prop
  have ha : ContDiff ℝ ∞ (fun v : Input × Point 2 => v.1.2.2.2) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun v : Input × Point 2 => v.1.1.2*v.1.2.2.2) := by fun_prop
  have hc := Angular.safe_regular.comp (Model.smoothD ha hw)
  have hd := Angular.safe_regular.comp (Model.smoothD hb hw)
  have he : ContDiff ℝ ∞ (fun v : Input × Point 2 =>
      cut (1/32) (v.1.2.2.1.1+v.2) * Angular.shell 1 (point v.1 v.2) * exp (5*v.1.1.1)) :=
    (((cut_smooth _).comp (by fun_prop)).mul ((Angular.shell_smooth 1).comp hh)).mul
      (by fun_prop)
  have hz := ((he.mul (hc.pow 5)).div (hd.pow 6)
    (fun _ => (pow_pos (safe_pos _) _).ne')).mul ((contDiff_pi.mp hh i).div_const 2)
  exact hz

theorem D_change (s : ℝ) (hℓ : 0 < ℓ) (y : Point 2) :
    D (s*ℓ^2) (ℓ⁻¹ • y) = D s y := by
  rw [Source.Motion.D,Q,quadratic_smul,Source.Motion.D,Q]
  field_simp

theorem first (d : Data) (u R ℓ : ℝ) (x : Point 2) (v z : Point 2) :
    point (data d u R ℓ x v) z = R⁻¹ • (x+side R • (v+z)) := by
  simp only [point,data,smul_add,smul_smul,inv_mul_eq_div]

theorem norm_le (b : Box d u R ℓ x) (hv : ‖v‖ ≤ 1) : ‖data d u R ℓ x v‖ ≤ 20 := by
  have hr := b.positive
  have hl := b.length_pos
  have hs := b.curvature_pos
  simp only [data,Prod.norm_def,max_le_iff,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg b.valid.time.1,abs_of_nonneg b.motion.1,abs_of_nonneg (inv_pos.mpr hr).le,
    abs_of_nonneg (div_pos b.extent hr).le,abs_of_nonneg (div_pos hr hl).le,
    abs_of_nonneg (mul_pos hs (sq_pos_of_pos hl)).le]
  rw [inv_mul_eq_div,div_le_iff₀ hr,div_le_iff₀ hr,div_le_iff₀ hl]
  exact ⟨⟨b.valid.time.2.trans (by norm_num),b.motion.2.trans (by norm_num)⟩,
    ⟨b.center.2,by linarith only [b.relative_side,hr]⟩,
    ⟨hv.trans (by norm_num),by linarith only [b.small,hl]⟩,b.curvature_small.trans (by norm_num)⟩

end Amplitude
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
