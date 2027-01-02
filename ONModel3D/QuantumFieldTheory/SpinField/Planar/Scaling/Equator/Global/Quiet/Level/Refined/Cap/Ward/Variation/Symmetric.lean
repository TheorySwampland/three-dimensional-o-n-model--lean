module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Strong
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Centered differences retain a derivative and permit a common even
radius in the two factors. A strong derivative implies norm
continuity of the adjoint at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Filter Set
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℝ] E} {a b : E →L[ℝ] E} {x : ℝ → E} {y : E}
local notation "L₀" => 𝓝[≠] (0:ℝ)

theorem backward : Tendsto (fun t : ℝ => -t) L₀ L₀ := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact neg_ne_zero.mpr ht

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def center (f : ℝ → F) (t : ℝ) := (2*t)⁻¹ • (f t - f (-t))

def Symmetric (f : ℝ → F) (v : F) := Tendsto (center f) L₀ (𝓝 v)

theorem symmetric {f : ℝ → F} {v : F} (h : HasDerivAt f v 0) : Symmetric f v := by
  have hd : Tendsto (fun t : ℝ => t⁻¹ • (f t-f 0)) L₀ (𝓝 v) := by
    simpa only [zero_add] using h.tendsto_slope_zero
  have hc := (hd.add (hd.comp backward)).const_smul (1/2:ℝ)
  rw [← two_smul ℝ,smul_smul,div_mul_cancel₀ _ two_ne_zero,one_smul] at hc
  refine hc.congr fun t => ?_
  simp only [Function.comp_apply,center,inv_neg,neg_smul,mul_inv,one_div]
  module

omit [CompleteSpace E] in
theorem central (h : ∀ z, HasDerivAt (fun t => A t z) (a z) 0) : Strong (center A) a :=
  fun z => symmetric (h z)

theorem continuity (h : ∀ z, HasDerivAt (fun t => A t z) (a z) 0) :
    Tendsto A L₀ (𝓝 (A 0)) := by
  let Q (t : ℝ) := t⁻¹ • (A t - A 0)
  have hd : Strong Q a := by
    intro z
    simpa only [Q,_root_.smul_apply,_root_.sub_apply,zero_add] using (h z).tendsto_slope_zero
  have hc := hd.small.add_const (A 0)
  rw [zero_add] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (congrArg (· + A 0) (smul_inv_smul₀ (show t ≠ 0 from ht) (A t-A 0))).trans
    (sub_add_cancel _ _)

theorem adjoints (h : ∀ z, HasDerivAt (fun t => A t z) (a z) 0) (z : E) :
    Tendsto (fun t => (A t).adjoint z) L₀ (𝓝 ((A 0).adjoint z)) := by
  have hc : Continuous (fun L : E →L[ℝ] E => L.adjoint z) :=
    ContinuousLinearMap.adjoint.continuous.clm_apply continuous_const
  exact (hc.tendsto _).comp (continuity h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
