module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Axis

/-! A dyadic eigenwave in the exact terminal range must come from
the corresponding radial energy level. This uses the full spectral
resolution and injectivity, without a bound for the inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber level)
open Mixing (Resolution RegularHeat multiplier)
open Delete.Exterior (Motion System)

variable {P : Fiber} {x : P.E} {d : ℝ}

theorem coordinate (v : Resolution P) (e : ℝ) (k : ℕ) :
    ⟪v.mode e,v.state k⟫_ℝ = multiplier k e * ‖v.mode e‖^2 := by
  have hs : HasSum (fun f => ⟪v.mode e,multiplier k f • v.mode f⟫_ℝ)
      ⟪v.mode e,v.state k⟫_ℝ := (innerSL ℝ _).hasSum (v.expansion k)
  refine (hs.unique (hasSum_single e (fun f hf => ?_))).trans ?_
  · rw [real_inner_smul_right,Mixing.distinct (v.eigen e) (v.eigen f) hf.symm,mul_zero]
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem spectrum (v : Resolution P) (he : v.state 1 = (2:ℝ)^(-d) • v.state 0) :
    v.state 0 ∈ level P.heat d := by
  have hv : HasSum v.mode (v.state 0) := by
    simpa only [multiplier,pow_zero,Real.one_rpow,one_smul] using v.expansion 0
  have h₁ (e : ℝ) (hne : e ≠ d) : v.mode e = 0 := by
    have hu := coordinate v e 1
    rw [he,real_inner_smul_right,coordinate,multiplier,multiplier,pow_zero,Real.one_rpow,
      one_mul,pow_one] at hu
    by_contra hn
    have hpow := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) hu
    exact hne (neg_injective ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow).symm)
  rw [hv.unique (hasSum_single d h₁)]
  exact v.eigen d

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} [CompleteSpace P.E]
  {A : Frame P l} {G : Motion P} {b : ℝ} {J : ℕ}

theorem recover (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
    (he : G.H (G.terminal 1 x) = (2:ℝ)^(-d) • G.terminal 2 x) :
    x ∈ level P.heat d := by
  obtain ⟨v,rfl⟩ := hh.resolve x
  have hs := Model.successor h hn one_pos v 0
  rw [Ratio.one,mul_one,he,← map_smul] at hs
  exact spectrum v (G.terminal_injective (by norm_num : (0:ℝ)<2) hs.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end
