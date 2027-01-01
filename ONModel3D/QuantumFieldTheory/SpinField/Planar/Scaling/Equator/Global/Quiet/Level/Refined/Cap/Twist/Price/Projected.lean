module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Real

/-! The terminal rows have a full real representative at each
finite level. The uniform estimate is only required on the
magnetic subspace. -/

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

def Projected (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (K : Submodule ℂ H) (V : Motion H) (F : H → ℝ) (r : ℝ) : Prop :=
  ∃ w : H, Actual u v (F ∘ V.symm) w ∧
    ∀ z ∈ K, ‖z‖ ≤ 1 → ‖⟪w,z⟫_ℂ‖ ≤ r

variable {u : Cyclic M Ω} {v : Cyclic M.commutant Ω}
    {K : Submodule ℂ H} {V : Motion H} {r s : ℝ}

theorem Projected.mono (h : Projected u v K V F r) (hr : r ≤ s) :
    Projected u v K V F s := by
  obtain ⟨w,hw,ha⟩ := h
  exact ⟨w,hw,fun z hz he => (ha z hz he).trans hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
