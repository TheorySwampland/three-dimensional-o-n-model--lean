module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The weak limit of a shrinking reset is a scalar. A small enough reset therefore
takes away a fixed fraction of the squared norm of any given vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E} {M : ℝ → VonNeumannAlgebra E}
    {B : Set (E →L[ℂ] E)} {J : Conjugation E}

open Equator.Loop.Time.Light.Edge (weak weak_inner)

namespace Fading

variable {A : E →L[ℂ] E} (hA : Fading Ω l p A) (hd : DenseRange (p 1))
include hA hd

private theorem weak_value (x : E) :
    Tendsto (fun t => ⟪x, lowered l t A x⟫_ℂ) (Ultrafilter.of (atTop : Filter ℝ))
      (𝓝 (⟪Ω, A Ω⟫_ℂ * (‖x‖ : ℂ) ^ 2)) := by
  let W : Ultrafilter ℝ := Ultrafilter.of atTop
  let Z t := lowered l t A
  have hn : ∀ t, ‖Z t‖ ≤ ‖A‖ := fun t => (StarAlgEquiv.norm_map (l (-t)).conjStarAlgEquiv A).le
  let C : E →L[ℂ] E := ⟪Ω, A Ω⟫_ℂ • (1 : E →L[ℂ] E)
  have hc (u v : E) : ⟪u, C v⟫_ℂ = ⟪Ω, A Ω⟫_ℂ * ⟪u, v⟫_ℂ := inner_smul_right _ _ _
  have he : weak W Z hn = C := by
    refine DFunLike.coe_injective (hd.equalizer (weak W Z hn).continuous C.continuous (funext fun y => ?_))
    refine ext_inner_left ℂ fun z => ?_
    refine congrFun (hd.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const) (funext fun u => ?_)) z
    change ⟪p 1 u, weak W Z hn (p 1 y)⟫_ℂ = ⟪p 1 u, C (p 1 y)⟫_ℂ
    rw [hc]
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨T,hT⟩ := hA (ε / (‖u‖ * ‖y‖ + 1)) (by positivity)
    refine le_of_tendsto ((weak_inner W Z hn (p 1 u) (p 1 y)).dist tendsto_const_nhds) ?_
    filter_upwards [(eventually_ge_atTop T).filter_mono (Ultrafilter.of_le atTop)] with t ht
    rw [dist_eq_norm]
    refine (hT t ht u y).trans ?_
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hw := weak_inner W Z hn x x
  rw [he,hc,inner_self_eq_norm_sq_to_K] at hw
  exact hw

/-- Choose one scale at which a reset reduces the squared norm. -/
theorem reduce (ha : ∀ x, ‖x - A x‖ ^ 2 ≤ ‖x‖ ^ 2 - (⟪x, A x⟫_ℂ).re)
    (hc : 0 < (⟪Ω, A Ω⟫_ℂ).re) (x : E) :
    ∃ t ≥ (0:ℝ), ‖x - lowered l t A x‖ ^ 2 ≤ (1 - (⟪Ω, A Ω⟫_ℂ).re / 2) * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0,le_rfl,by simp [hx]⟩
  have h : Tendsto (fun t => (⟪x, lowered l t A x⟫_ℂ).re) (Ultrafilter.of (atTop : Filter ℝ))
      (𝓝 ((⟪Ω, A Ω⟫_ℂ).re * ‖x‖ ^ 2)) := by
    have hw := (Complex.continuous_re.tendsto _).comp (hA.weak_value hd x)
    rwa [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hw
  have h₁ := h.eventually_const_lt (mul_lt_mul_of_pos_right (half_lt_self hc)
    (pow_pos (norm_pos_iff.mpr hx) 2))
  obtain ⟨t,ht,h₂⟩ := (((eventually_ge_atTop (0:ℝ)).filter_mono (Ultrafilter.of_le atTop)).and h₁).exists
  refine ⟨t,ht,?_⟩
  let u := l (-t)
  have h₃ := ha (u.symm x)
  rw [← u.norm_map (_ - _), map_sub, u.apply_symm_apply, u.symm.norm_map,
    ← u.inner_map_map, u.apply_symm_apply] at h₃
  change (⟪Ω, A Ω⟫_ℂ).re / 2 * ‖x‖ ^ 2 < (⟪x, u (A (u.symm x))⟫_ℂ).re at h₂
  change ‖x - u (A (u.symm x))‖ ^ 2 ≤ _
  linarith

end Fading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
