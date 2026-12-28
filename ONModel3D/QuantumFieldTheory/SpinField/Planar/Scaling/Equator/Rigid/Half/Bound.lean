module

public import UniqueCFT.Analysis.Modular.Inclusion.Maximum
public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith

/-! The maximum principle for bounded holomorphic data continuous
through the two edges. The real-part version will be used with analytic
majorants of the boundary norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Filter Set UniqueCFT.Modular.Borchers
open UniqueCFT.Modular.Inclusion (base_point top_point)
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {h : ℂ → ℂ} {z : ℂ} {C : ℝ}

structure Bounded (f : ℂ → E) : Prop where
  diff : DifferentiableOn ℂ f UniqueCFT.Modular.Borchers.interior
  continuous : ContinuousOn f strip
  bound : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ strip, ‖f z‖ ≤ B

theorem Bounded.of_bound (hd : DifferentiableOn ℂ f UniqueCFT.Modular.Borchers.interior)
    (hc : ContinuousOn f strip) {B : ℝ} (hb : ∀ z ∈ strip, ‖f z‖ ≤ B) : Bounded f :=
  ⟨hd, hc, |B| + 1, by positivity, fun _ hz =>
    (hb _ hz).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun z => f z - g z) := by
  obtain ⟨B, _, hb⟩ := hf.bound
  obtain ⟨D, _, hd⟩ := hg.bound
  exact of_bound (hf.diff.sub hg.diff) (hf.continuous.sub hg.continuous)
    (fun z hz => (norm_sub_le ..).trans (add_le_add (hb z hz) (hd z hz)))

theorem closed : IsClosed strip :=
  (isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const)

theorem Bounded.maximum (hf : Bounded f) (hl : ∀ t : ℝ, ‖f t‖ ≤ C)
    (hu : ∀ t : ℝ, ‖f (t + π * I)‖ ≤ C) (hz : z ∈ strip) : ‖f z‖ ≤ C := by
  have hd : DiffContOnCl ℂ f (im ⁻¹' Ioo 0 π) :=
    ⟨hf.diff, hf.continuous.mono (closure_minimal (interior_le.trans punctured_le) closed)⟩
  apply PhragmenLindelof.horizontal_strip hd _ _ _ hz.1 hz.2
  · obtain ⟨B, _, hb⟩ := hf.bound
    refine ⟨0, by rw [sub_zero, div_self Real.pi_ne_zero]; exact zero_lt_one,
      0, Asymptotics.IsBigO.of_bound B ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hb w ⟨hw.1.le, hw.2.le⟩
  · intro w hw
    have he := re_add_im w
    rw [hw, ofReal_zero, zero_mul, add_zero] at he
    exact he ▸ hl w.re
  · intro w hw
    have he := re_add_im w
    rw [hw] at he
    exact he ▸ hu w.re

theorem Bounded.real_maximum (hf : Bounded h) (hl : ∀ t : ℝ, (h t).re ≤ C)
    (hu : ∀ t : ℝ, (h (t + π * I)).re ≤ C) (hz : z ∈ strip) : (h z).re ≤ C := by
  obtain ⟨B, _, hb⟩ := hf.bound
  have he : Bounded (fun w => Complex.exp (h w)) := by
    refine of_bound hf.diff.cexp hf.continuous.cexp (B := Real.exp B) fun w hw => ?_
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans (hb w hw))
  rw [← Real.exp_le_exp, ← norm_exp]
  apply he.maximum _ _ hz <;> intro t <;> rw [norm_exp, Real.exp_le_exp]
  · exact hl t
  exact hu t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
end
