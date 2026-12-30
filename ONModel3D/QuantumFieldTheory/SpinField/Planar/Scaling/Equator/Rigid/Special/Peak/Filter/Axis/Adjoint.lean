module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mixed kernel yields a strong derivative for the adjoint
motion and computes its squared norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

attribute [local instance] InnerProductSpace.complexToReal

section Scalar

variable {ι : Type*} {u : Filter ι} {f g : ι → ℝ}

private theorem approach (hf : Tendsto f u (𝓝[>] 0)) (hg : Tendsto g u (𝓝[>] 0)) :
    Tendsto (fun i => g i/(1+f i)) u (𝓝[>] 0) := by
  obtain ⟨hf,hf'⟩ := tendsto_nhdsWithin_iff.mp hf
  obtain ⟨hg,hg'⟩ := tendsto_nhdsWithin_iff.mp hg
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [zero_div] using! hg.div (hf.const_add 1) (by norm_num)
  filter_upwards [hf',hg'] with i h₁ h₂
  exact div_pos h₂ (add_pos one_pos h₁)

private theorem remainder_limit (d : ℝ) (hf : Tendsto f u (𝓝[>] 0))
    (hg : Tendsto g u (𝓝[>] 0)) :
    Tendsto (fun i => remainder d (f i) (g i)) u (𝓝 d) := by
  obtain ⟨hf,hf'⟩ := tendsto_nhdsWithin_iff.mp hf
  obtain ⟨hg,hg'⟩ := tendsto_nhdsWithin_iff.mp hg
  have hz : Tendsto (fun i => 1+f i+g i) u (𝓝 1) := by
    simpa only [add_zero] using! (hf.const_add 1).add hg
  have ht : Tendsto (fun i => f i*g i/(1+f i+g i)) u (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_mul, zero_div] using! (hf.mul hg).div hz one_ne_zero
    filter_upwards [hf',hg'] with i h₁ h₂
    exact div_pos (mul_pos h₁ h₂) (add_pos (add_pos one_pos h₁) h₂)
  simpa only [remainder, Function.comp_def, add_zero, Real.one_rpow, one_mul, div_one] using!
    (((hg.const_add 1).rpow_const (p := -d) (Or.inl (by norm_num))).mul
      ((one_slope d).comp ht)).div hz one_ne_zero

end Scalar

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

theorem reverse_slope_exists (hx : x ∈ layer T d) :
    ∃ y, Tendsto (quotient (reverse J l p) x) (𝓝[>] 0) (𝓝 y) ∧
      ‖y‖^2 = ‖lower J l p d x - d • x‖^2 + 2*d*‖x‖^2 := by
  let u := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))
  have hf : Tendsto Prod.fst u (𝓝[>] 0) := tendsto_fst
  have hg : Tendsto Prod.snd u (𝓝[>] 0) := tendsto_snd
  have h₁ := (tendsto_nhdsWithin_iff.mp hf).1
  have h₂ := (tendsto_nhdsWithin_iff.mp hg).1
  have hc := ((h₁.const_add 1).inv₀ (by norm_num)).mul
    ((h₂.const_add 1).inv₀ (by norm_num))
  have hq : Tendsto (quotient (bend J l p) x) (𝓝[>] 0) (𝓝 (lower J l p d x - d • x)) :=
    bend_slope hh hs hx
  have hm := (hq.comp (approach hf hg)).inner (𝕜 := ℝ) (hq.comp (approach hg hf))
  have ha := ((remainder_limit d hf hg).add (remainder_limit d hg hf)).mul_const (‖x‖^2)
  have hl := (hc.mul hm).add ha
  rw [add_zero, inv_one, one_mul, one_mul, real_inner_self_eq_norm_sq, ← two_mul] at hl
  refine limit_of_inner (hl.congr' ?_)
  filter_upwards [hf.eventually self_mem_nhdsWithin, hg.eventually self_mem_nhdsWithin] with q hq hq'
  exact (quotient_inner hh hs hx hq hq').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
