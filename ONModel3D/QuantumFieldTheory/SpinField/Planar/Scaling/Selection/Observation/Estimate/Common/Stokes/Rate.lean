module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Initial

/-! The free prediction radius lies inside the lattice exclusion
hole. Even after every fixed loss in this radius, a positive power
of the report width dominates any prescribed mesh error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing error)
open Mesh (Parameters depth)
open Response.Root (Scale)

variable {α κ ξ σ A ε C : ℝ}

def predictionRadius (ξ σ t : ℝ) := Contact.width ξ (2*σ) t / 64

theorem radius_bounds (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∀ᶠ t in atTop,
      let L := predictionRadius ξ σ t
      2 ≤ L ∧ L ≤ terminal t ∧
        (terminal t:ℝ) / L ≤ 128 * error ξ t ^ (-(2*σ)) := by
  have hτ : 0 < 2*σ := by positivity
  filter_upwards [Contact.width_bounds hξ hξ₁ hτ,
    (Contact.tendsto_width hξ hξ₁ hτ).eventually_ge_atTop 128,
    eventually_ge_atTop (0:ℝ)] with t ht hm ht₀
  intro L
  let m := Contact.width ξ (2*σ) t
  have hL : 2 ≤ L := by unfold L predictionRadius; omega
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hh := ht.2.2.1
  rw [Ward.Stream.radius_eq ht₀] at hh
  refine ⟨hL,by unfold L predictionRadius; omega,?_⟩
  have hfloor : (terminal t:ℝ) * error ξ t ^ (2*σ) < (m:ℝ) + 1 := by
    unfold m Contact.width
    rw [Ward.Stream.radius_eq ht₀]
    exact Nat.lt_floor_add_one _
  have hs : m+1 ≤ 64*(L+1) := by unfold m L predictionRadius; omega
  have he : (m:ℝ)+1 ≤ 64*((L:ℝ)+1) := by exact_mod_cast hs
  have hp := Real.rpow_pos_of_pos (Speed.error_pos ξ t) (2*σ)
  rw [Real.rpow_neg (Speed.error_pos ξ t).le,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) hp]
  linarith only [hfloor,he,hl]

theorem negligible (hp : Parameters α κ) (hξ : 0 < ξ)
    (hδ : ξ < 1/200 * (α/20) * κ) (hε : 0 < ε) (hC : 0 < C) (A q K p : ℝ) :
    ∀ᶠ t in atTop,
      let h := reportScale α κ (terminal t)
      C * error ξ t ^ K * (h^ε * depth A h ^ q) ≤ error ξ t ^ p := by
  have hg := reportScale_bound hp.alpha hp.kappa
  have h₁ := Mesh.absorb_depth hg hε A q
  have h₂ := report_negligible hg (half_pos hε) hξ hδ (p-K)
  filter_upwards [tendsto_terminal.eventually h₁,h₂.eventually_le_const (inv_pos.mpr hC)]
    with t hu ht
  intro h
  have he := Speed.error_pos ξ t
  rw [div_le_iff₀ (Real.rpow_pos_of_pos he _),le_inv_mul_iff₀ hC] at ht
  calc
    _ ≤ C * error ξ t ^ K * h^(ε/2) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = error ξ t ^ K * (C * h^(ε/2)) := by ring
    _ ≤ error ξ t ^ K * error ξ t ^ (p-K) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [← Real.rpow_add he,show K + (p-K) = p by ring]

theorem scale (hp : Parameters α κ) (hA : 0 ≤ A) :
    ∀ᶠ t in atTop, Scale (terminal t) A (reportScale α κ (terminal t)) := by
  have hg := reportScale_bound hp.alpha hp.kappa
  exact tendsto_terminal.eventually (Response.Root.eventual_scale hA
    (tendsto_nhdsWithin_iff.mpr ⟨hg.tendsto_zero,hg.positive⟩) hp.length)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
