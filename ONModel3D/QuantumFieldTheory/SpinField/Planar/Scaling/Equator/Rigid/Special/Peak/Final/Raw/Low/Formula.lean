module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Amplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact coefficient variation when the two angular windows have
already reached their plateau on a common annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open Source.Gate (safe safe_eq)
open scoped ContDiff

namespace Amplitude

theorem safe_recover (s : ℝ) (hs : 0 ≤ s) (hl : 0 < ℓ) (y : Point 2) :
    safe (D (s*ℓ^2) (ℓ⁻¹ • y)) = D s y := by
  rw [D_change s hl,Source.Motion.D,safe_eq ((by norm_num : (1:ℝ)/16 ≤ 1).trans
    (le_add_of_nonneg_right (Q_nonneg hs y)))]

theorem model (b : Box d u R ℓ x) (hd : deep d) (hr : 10^6*d.s ≤ R)
    (i : Fin 3) (v z : Point 2) :
    (tile d u R x).amplitude (window d R) i (v+z) = R*profile i (data d u R ℓ x v) z := by
  let y := x+side R • (v+z)
  have hp := b.positive
  have hs := b.curvature_pos
  have hl := b.length_pos
  have hu := b.motion.1
  have hh : (R/ℓ) • (R⁻¹ • y) = ℓ⁻¹ • y := by rw [smul_smul]; congr 1; field_simp
  have he : (tile d u R x).source (v+z) = y := rfl
  rw [Tile.amplitude,he,window,b.sector_eq hd hr,profile]
  dsimp only
  rw [first]
  simp only [data]
  change _ = R * (_ * Angular.shell 1 (R⁻¹ • y) * exp (5*d.t) *
    safe (D (d.s*ℓ^2) ((R/ℓ) • R⁻¹ • y))^5 /
      safe (D (u*(d.s*ℓ^2)) ((R/ℓ) • R⁻¹ • y))^6 * ((R⁻¹ • y) i/2))
  rw [← Angular.shell_change hp,hh,safe_recover _ hs.le hl,← mul_assoc u,
    safe_recover _ (mul_nonneg hu hs.le) hl]
  have hq := Q_nonneg hs.le y
  have ht := D_pos hs.le y
  have ha : 0 < D (u*d.s) y := D_pos (mul_nonneg hu hs.le) y
  have hb : exp (6*d.t) = exp (5*d.t)*exp d.t := by
    rw [← exp_add]; congr 1; ring
  change _ * (exp (6*d.t)*J d.s y u^6*(2*Source.Motion.b d.t d.s y i)) = _
  rw [hb,Source.Motion.J,Source.Motion.b,Angular.slot_eq,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,exp_neg]
  field_simp
  ring

theorem exact_derivative (b : Box d u R ℓ x) (hd : deep d) (hr : 10^6*d.s ≤ R)
    (i : Fin 3) (v : Point 2) (j : ℕ) (V : Fin j → Point 2) :
    iteratedFDeriv ℝ j ((tile d u R x).amplitude (window d R) i) v V =
      R*iteratedFDeriv ℝ j (profile i (data d u R ℓ x v)) 0 V := by
  let f := (tile d u R x).amplitude (window d R) i
  let g := profile i (data d u R ℓ x v)
  have hg : ContDiff ℝ ∞ g := by
    have hh : ContDiff ℝ ∞ (fun z : Point 2 => (data d u R ℓ x v,z)) :=
      contDiff_const.prodMk contDiff_id
    have h := (regular i).comp hh
    exact h
  have he : (fun z => f (v+z)) = R • g := funext (model b hd hr i v)
  have hh := congrArg (fun k => iteratedFDeriv ℝ j k 0 V) he
  change iteratedFDeriv ℝ j (fun z => f (v+z)) 0 V = iteratedFDeriv ℝ j (R • g) 0 V at hh
  rw [iteratedFDeriv_comp_add_left,add_zero,iteratedFDeriv_const_smul_apply
    (contDiff_infty.mp hg j).contDiffAt] at hh
  exact hh

end Amplitude
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
