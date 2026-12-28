module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Sieve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Axis

/-! The ratio required for absorption is fixed before choosing
the gap between scales. The ordinary anchor uses only the local
two-point majorant and the susceptibility at the larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open StatisticalMechanics.PhaseDiagram NonGaussian.Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Diagonal (cost cost_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Jump (tile mem_tile full)

def ordinary (e : ℝ) : ℝ := 16 * pointDecayConstant * e

def tolerance (K k A e ξ : ℝ) : ℝ :=
  ξ / (8 * K * A * cost k * (729 + ordinary e))

variable {K k b f m g A e ξ : ℝ}

theorem ordinary_pos (he : 0 < e) : 0 < ordinary e :=
  mul_pos (mul_pos (by norm_num) pointDecayConstant_pos) he

theorem tolerance_pos (hK : 1 ≤ K) (hk : 1 ≤ k) (hA : 0 < A)
    (he : 0 < e) (hξ : 0 < ξ) : 0 < tolerance K k A e ξ := by
  have hp := cost_pos hk
  have ht := ordinary_pos he
  have h := zero_lt_one.trans_le hK
  unfold tolerance
  positivity

theorem small (hK : 1 ≤ K) (hk : 1 ≤ k) (hA : 0 < A) (he : 0 < e) (hξ : 0 < ξ)
    (hg : 0 < g) (hm : 0 < m) (hf : 0 < f)
    (hd : b / m ≤ tolerance K k A e ξ * (f / g)) :
    A*b / (ξ/(4*K)) * ratio k g f * (729 + ordinary e) ≤ m/2 := by
  have hp := cost_pos hk
  have ht := ordinary_pos he
  have h := zero_lt_one.trans_le hK
  unfold tolerance at hd
  unfold ratio
  field_simp at hd ⊢
  linarith only [hd]

variable {I E : Type} [Fintype I] [Fintype E] {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {β : Band} {s t : ℕ}

theorem ordinary_bound (ht : 1 ≤ t) (hu : full G q P β s)
    (he : Weak.level β t ^ 2 ≤ e * m)
    {i w : Site} (hi : i ∈ box (3*s)) (hw : w ∈ box (3*s)) (hd : w-i ∉ box (t/2)) :
    response G q (P w) (P i) ≤ ordinary e * m := by
  have hz : (t:ℝ) ≤ ((2:ℕ):ℝ)*‖w-i‖ := by
    have hh := lt_of_not_ge (mt Decay.Radial.mem_box_iff.mpr hd)
    obtain ⟨j,hj⟩ := Decay.Radial.exists_rad (w-i)
    rw [← hj] at hh
    have hr : t ≤ 2*((w-i) j).natAbs := by omega
    have ha := NonGaussian.NearLeg.abs_coord (w-i) j
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at ha
    exact (by exact_mod_cast hr : (t:ℝ) ≤ ((2:ℕ):ℝ) * ((w-i) j).natAbs).trans
      (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
  have h := Ratio.Window.point_density (Return.Active.band β) ht (by decide : 0 < 2) hz
  rw [response_comm]
  refine (hu i hi w hw).trans ((mul_le_mul_of_nonneg_left h zero_le_two).trans ?_)
  rw [Weak.level_sq (in_band β.property)] at he
  have hb : NonGaussian.Threshold.boxDensity (XY.freeState β) t ≤ e * m := he
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (mul_nonneg pointDecayConstant_pos.le (by positivity : 0 ≤ ((2:ℕ):ℝ)^3))) zero_le_two).trans_eq
    (by unfold ordinary; push_cast; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
