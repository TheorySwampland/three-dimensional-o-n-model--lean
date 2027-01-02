module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Move

/-! A representing row and its inverse spin image agree on all normalized magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open Set Filter Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {B : VonNeumannAlgebra H} {K : Submodule ℂ H}
    {Ω x z y : H} {F : H → ℝ} {C : ℝ}

open UniqueCFT.Geometry.Wedge (conjugate_inv)
variable {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

theorem Priced.rows (h : Priced B Ω U K F) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hΩ : ‖Ω‖ = 1) (hu : U Ω = Ω) (hK : Ω ∈ K)
    (hm : ∀ z ∈ K, U z ∈ K) (ht : ∀ z ∈ K, U (U z) = z) :
    ∃ y Z W, Signal.Represents u v K F y Z ∧ Signal.Represents u v K F (U.symm y) W ∧
      ⟪y,Ω⟫_ℂ = 0 := by
  obtain ⟨C,hC,hc⟩ := h.cost u v
  obtain ⟨y,Z,hZ⟩ := hc.represents hC hΩ
  have hi : conjugate U⁻¹ B = B := (congrArg (conjugate U⁻¹) h.same.symm).trans (conjugate_inv _ _)
  have hv : U⁻¹ Ω = Ω := U.symm_apply_eq.mpr hu.symm
  refine ⟨y,Z,fun n => Carry.move hi (Z n),hZ,⟨?_,?_⟩,?_⟩
  · refine (((U.symm.continuous.tendsto _).comp hZ.converges).congr' ?_)
    exact .of_forall fun n => Carry.move_quarter u v u v hi hv (Z n)
  · intro x z hp hx hz
    rw [← U.inner_map_map (U.symm y) z,U.apply_symm_apply,
      hZ.reads _ _ (Match.moved hp hu h.same) ((U.norm_map x).trans hx) (hm z hz),
      same_value hc hu h.same hp hx hz (hm z hz) (ht z hz)]
  rw [hZ.reads _ _ (vacuum_pair u v) hΩ hK,vacuum_value hc hΩ hu hK,Complex.ofReal_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
