module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Orbit

/-! It suffices to test self-adjoint operators in the algebra.
Use the complement of the projection onto the cyclic subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀
local notation "U₀" => (fun t => LinearIsometryEquiv.toLinearIsometry (unitary S₀ t))

theorem cycle (hc : Cyclic M.commutant Ω) {ψ : H}
    (ht : ∀ A ∈ M, IsSelfAdjoint A → A ψ = 0 → A Ω = 0) :
    Cyclic M.commutant ψ := by
  let D : Submodule ℂ H := M.commutant.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ H ψ).toLinearMap
  let K := D.topologicalClosure
  have hD (Y : H →L[ℂ] H) (hY : Y ∈ M.commutant) : Y ψ ∈ D := ⟨Y,hY,rfl⟩
  have hK : ∀ Y ∈ M.commutant, ∀ x ∈ K, Y x ∈ K := fun Y hY _ hx => by
    refine map_mem_closure Y.continuous hx fun _ hy => ?_
    obtain ⟨Z,hZ,rfl⟩ := hy
    exact hD _ (mul_mem hY hZ)
  have : CompleteSpace K := D.isClosed_topologicalClosure.completeSpace_coe
  let q : H →L[ℂ] H := 1 - K.starProjection
  have hq : q ∈ M := sub_mem (one_mem M) (Relative.projection_mem hK)
  have hψ : q ψ = 0 := by
    have hm : ψ ∈ K := D.le_topologicalClosure (hD 1 (one_mem _))
    exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr hm).symm
  have hΩ := ht q hq ((IsSelfAdjoint.one _).sub (isSelfAdjoint_starProjection K)) hψ
  have hz : ∀ x, q x = 0 := fun x => by
    refine congrFun (hc.equalizer q.continuous continuous_zero (funext fun Y => ?_)) x
    change q (Y.val Ω) = 0
    have hm := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp Y.property q hq) Ω
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hΩ, map_zero] at hm
    exact hm
  intro x
  have hx : x ∈ K := by
    have h₀ : K.starProjection x = x := (sub_eq_zero.mp (hz x)).symm
    rw [← h₀]
    exact Submodule.starProjection_apply_mem _ _
  refine closure_mono ?_ hx
  rintro _ ⟨Y,hY,rfl⟩
  exact ⟨⟨Y,hY⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
