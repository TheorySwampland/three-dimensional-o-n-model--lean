module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The translation of the time argument need only keep half the original
time. The report gain then absorbs every prescribed exponential in
the window size as well as the fourth-power rescaling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical NonGaussian Filter Set
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Discrete.Change.Coarse (trajectory)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing error)
open Real (exp log)
open Linear (Entries)

variable {α κ ξ D E K ε δ : ℝ} {V : ℝ → Raw}

private theorem small (hp : Parameters α κ) (hξ : 0 < ξ) (hδ : ξ < 1/200 * (α/20) * κ)
    (hε : 0 < ε) (D : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, t/2 ≤ s →
      D * reportScale α κ (terminal s)^ε ≤ (1/2) * error ξ t ^ K := by
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht := (report_negligible hh hε hξ hδ (K * 2^ξ)).const_mul D
  have hm : Tendsto (fun t : ℝ => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hm.eventually (eventually_forall_ge_atTop.mpr
    (ht.eventually_le_const (by norm_num : D * 0 < 1/2))),eventually_ge_atTop (0:ℝ)]
    with t hu ht' s hs
  have he := hu s hs
  rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos (Speed.error_pos ξ s) _)] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h := Real.rpow_le_rpow ht' (by linarith only [hs] : t ≤ 2*s) hξ.le
  rw [Real.mul_rpow (by norm_num) (by linarith only [ht',hs])] at h
  rw [error,error,← Real.exp_mul,← Real.exp_mul,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hK.le]

private theorem vector_rescale (U : Raw) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (u^4)⁻¹ • vector (spacing (log u+t)) U = vector (spacing t) U := by
  funext j
  simp only [vector,Pi.smul_apply,spacing,Real.exp_neg,inv_inv,Real.exp_add,Real.exp_log hu,
    smul_smul,mul_pow,inv_mul_cancel_left₀ (by positivity : u^4 ≠ 0)]

theorem fast_curl (hp : Parameters α κ) (hξ : 0 < ξ) (hu : ξ < 1)
    (hδ : ξ < 1/200 * (α/20) * κ) (hε : 0 < ε) (hd : 0 < δ) (hK : 0 < K)
    (h : ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s-t| ≤ t^ξ →
      Curled (exp s) (vector (spacing s) (V t))
        (D * reportScale α κ (terminal s)^ε + E * reportScale α κ (terminal t)^δ)) :
    ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u → |log u| ≤ t^ξ →
      Curled (u*exp t) (vector (spacing t) (V t)) (error ξ t ^ K) := by
  have hk : 0 < K+4 := by positivity
  filter_upwards [h,small hp hξ hδ hε D hk,small hp hξ hδ hd E hk,Change.late hu 1,
    eventually_ge_atTop (0:ℝ)] with t hm hs ht hl ht' u he hlog
  have heu := Speed.error_pos ξ t
  have hu' := heu.trans_le he
  have hv := (hm (log u + t) (by rwa [add_sub_cancel_right])).smul ((u^4)⁻¹)
  rw [vector_rescale _ hu',Real.exp_add,Real.exp_log hu',
    abs_of_pos (by positivity : 0 < (u^4)⁻¹)] at hv
  have hh : t/2 ≤ log u + t := by linarith only [hl,(abs_le.mp hlog).1]
  have h₁ := add_le_add (hs _ hh) (ht _ (half_le_self ht'))
  rw [← add_mul,add_halves,one_mul] at h₁
  have h₂ : (u^4)⁻¹ ≤ (error ξ t ^ (4:ℕ))⁻¹ := by gcongr
  intro f hf i j
  refine (hv f hf i j).trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (u^4)⁻¹)).trans
    ((mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg heu.le _)).trans_eq ?_))
  rw [Real.rpow_add heu,Real.rpow_ofNat,mul_comm (error ξ t ^ K),
    inv_mul_cancel_left₀ (by positivity : error ξ t ^ (4:ℕ) ≠ 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
