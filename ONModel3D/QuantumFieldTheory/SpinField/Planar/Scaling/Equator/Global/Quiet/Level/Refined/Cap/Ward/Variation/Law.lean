module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Symmetric
import Mathlib.Analysis.Complex.Basic

/-! Centered derivatives are stable under continuous real linear maps.
They determine an ordinary derivative as soon as differentiability
is known independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Filter Set
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℝ] E} {a b : E →L[ℝ] E} {x : ℝ → E} {y : E}
local notation "L₀" => 𝓝[≠] (0:ℝ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f g : ℝ → F} {v : F}

theorem Symmetric.congr (h : Symmetric f v) (he : g =ᶠ[𝓝 0] f) : Symmetric g v := by
  have h₁ := he.filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have h₂ := backward.eventually h₁
  refine (show Tendsto _ _ _ from h).congr' ?_
  filter_upwards [h₁,h₂] with t ht ht'
  rw [center,center,ht,ht']

theorem Symmetric.unique (h : Symmetric f v) (hd : DifferentiableAt ℝ f 0) :
    HasDerivAt f v 0 := by
  have he := tendsto_nhds_unique (show Tendsto _ _ _ from h)
    (show Tendsto _ _ _ from symmetric hd.hasDerivAt)
  exact he.symm ▸ hd.hasDerivAt

theorem Symmetric.zero (h : Symmetric f v) (he : ∀ᶠ t in 𝓝 (0:ℝ), f t = f 0) :
    v = 0 := by
  have hd := (hasDerivAt_const (0:ℝ) (f 0)).congr_of_eventuallyEq he
  exact (h.unique hd.differentiableAt).unique hd

theorem Symmetric.map (h : Symmetric f v) (T : F →L[ℝ] D) :
    Symmetric (fun t => T (f t)) (T v) := by
  have hh : Tendsto (fun t => T (center f t)) L₀ (𝓝 (T v)) :=
    (T.continuous.tendsto v).comp h
  exact hh.congr fun t => by rw [center,center,map_smul,map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
