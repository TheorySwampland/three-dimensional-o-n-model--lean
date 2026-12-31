module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Keep the rapidity in the two hyperboloid readings. A bounded
change between radii one and two then bounds the primary coefficient
on the entire real boost orbit, including twist exactly one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Real Set Filter
open scoped Topology

variable {a f : ℝ → ℂ} {K C R d : ℝ}

def change (a : ℝ → ℂ) (d s : ℝ) :=
  (2:ℝ)^d • a (arsinh (2*s)) - a (arsinh s)

theorem growth (hf : Continuous f) (hk : 1 < K) (hr : 0 < R)
    (h : ∀ x : ℝ, R ≤ |x| → ‖K • f (2*x) - f x‖ ≤ C) :
    ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-(2*R)) (2*R)).Nonempty from ⟨0,by constructor <;> linarith⟩)
    hf.norm.continuousOn
  refine ⟨max ‖f z‖ (C / (K-1)),fun x => ?_⟩
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-|x|) |x|).Nonempty from ⟨x,abs_le.mp le_rfl⟩) hf.norm.continuousOn
  refine (hm (show x ∈ Icc (-|x|) |x| from abs_le.mp le_rfl)).trans ?_
  by_cases hu : |y| ≤ 2*R
  · exact (hz (abs_le.mp hu)).trans (le_max_left _ _)
  have he : R ≤ |y/2| := by rw [abs_div,show |(2:ℝ)| = 2 by norm_num]; linarith
  have ht := h (y/2) he
  rw [mul_div_cancel₀ _ two_ne_zero] at ht
  have hv := norm_sub_norm_le (K • f y) (f (y/2))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hk)] at hv
  have hw := hm (show y/2 ∈ Icc (-|x|) |x| by
    rw [mem_Icc,← abs_le,abs_div,show |(2:ℝ)| = 2 by norm_num]
    linarith only [abs_le.mpr hy,abs_nonneg x])
  refine le_trans ((le_div_iff₀ (sub_pos.mpr hk)).mpr ?_) (le_max_right _ _)
  change ‖f (y/2)‖ ≤ ‖f y‖ at hw
  linarith only [ht,hv,hw]

theorem bounded (ha : Continuous a) (hd : 0 < d) (hr : 0 < R)
    (h : ∀ x : ℝ, R ≤ |x| → ‖change a d x‖ ≤ C) :
    ∃ B : ℝ, ∀ t, ‖a t‖ ≤ B := by
  obtain ⟨B,hB⟩ := growth (ha.comp Real.continuous_arsinh)
    (one_lt_rpow (by norm_num : (1:ℝ) < 2) hd) hr h
  exact ⟨B,fun t => by simpa only [Function.comp_apply,arsinh_sinh] using hB (sinh t)⟩

theorem vanishes (hd : 0 < d) (ha : ∀ t, a t = a 0)
    (h : Tendsto (change a d) atTop (𝓝 0)) : ∀ t, a t = 0 := by
  have hc : Tendsto (change a d) atTop (𝓝 (((2:ℝ)^d - 1) • a 0)) := by
    refine tendsto_const_nhds.congr fun x => ?_
    rw [change,ha (arsinh (2*x)),ha (arsinh x),sub_smul,one_smul]
  have he := tendsto_nhds_unique hc h
  have hp : 0 < (2:ℝ)^d - 1 := sub_pos.mpr (one_lt_rpow (by norm_num) hd)
  exact fun t => (ha t).trans ((smul_eq_zero.mp he).resolve_left hp.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
