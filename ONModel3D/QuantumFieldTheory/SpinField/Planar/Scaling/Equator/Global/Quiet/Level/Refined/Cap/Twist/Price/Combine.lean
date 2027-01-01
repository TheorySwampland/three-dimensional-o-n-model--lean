module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Projected
import Mathlib.Tactic.Ring

/-! A difference of terminal readings retains the actual
full-sector row, while its projected bound adds the two fees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (response)
open Refined.Blend (Affine Growth fee)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}


open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion)

variable {u : Cyclic M Ω} {v : Cyclic M.commutant Ω}
    {K : Submodule ℂ H} {V : Motion H} {r s : ℝ} {G : H → ℝ} {x y : H}

theorem Actual.sub (h : Actual u v F x) (k : Actual u v G y) :
    Actual u v (fun z => F z - G z) (x-y) := by
  refine ⟨(LinearMap.range (Row.quarter u v)).topologicalClosure.sub_mem h.in_range k.in_range,
    fun Y => ?_⟩
  rw [inner_sub_left,Complex.sub_re,← h.reads Y,← k.reads Y]
  unfold response
  ring

theorem Actual.replace (h : Actual u v F x)
    (he : ∀ z, Blend.Prepared M Ω z → F z = G z) : Actual u v G x := by
  refine ⟨h.in_range,fun Y => ?_⟩
  rw [← h.reads Y,response,response,
    he (Ω + Y.val Ω) ⟨1 + Y.val,add_mem (one_mem _) Y.property.1,by simp⟩,
    he (Ω - Y.val Ω) ⟨1 - Y.val,sub_mem (one_mem _) Y.property.1,by simp⟩]

theorem Projected.sub (h : Projected u v K V F r) (k : Projected u v K V G s) :
    Projected u v K V (fun z => F z - G z) (r+s) := by
  obtain ⟨x,hx,ha⟩ := h
  obtain ⟨y,hy,hb⟩ := k
  refine ⟨x-y,hx.sub hy,fun z hz he => ?_⟩
  rw [inner_sub_left]
  exact (norm_sub_le ..).trans (add_le_add (ha z hz he) (hb z hz he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
