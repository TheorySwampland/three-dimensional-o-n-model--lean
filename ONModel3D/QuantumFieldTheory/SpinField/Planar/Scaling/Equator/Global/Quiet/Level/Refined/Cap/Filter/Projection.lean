module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Closure
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Projecting the dense real range onto any finite band removes
the need to estimate a sequence of local operators. One operator
matches all matrix elements on the chosen band exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H}

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem match_band (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (hz : polar (standard u v) z = z) (L : Submodule ℝ H) [FiniteDimensional ℝ L] :
    ∃ X : Row.self M, Row.quarter u v X - z ∈ Lᗮ := by
  let P := L.orthogonalProjectionOnto
  let A := P.toLinearMap.comp (Row.quarter u v)
  let _ : FiniteDimensional ℝ (LinearMap.range A) :=
    FiniteDimensional.of_injective (LinearMap.range A).subtype (LinearMap.range A).subtype_injective
  have hc : IsClosed (P ⁻¹' (LinearMap.range A : Set L)) :=
    (LinearMap.range A).isClosed_of_finiteDimensional.preimage P.continuous
  have h : (LinearMap.range (Row.quarter u v) : Set H) ⊆
      P ⁻¹' (LinearMap.range A : Set L) := by
    rintro _ ⟨X,rfl⟩
    exact ⟨X,rfl⟩
  have hp : P z ∈ LinearMap.range A := closure_minimal h hc (dense u v hz)
  obtain ⟨X,hX⟩ := hp
  refine ⟨X,L.orthogonalProjectionOnto_eq_zero_iff.mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
