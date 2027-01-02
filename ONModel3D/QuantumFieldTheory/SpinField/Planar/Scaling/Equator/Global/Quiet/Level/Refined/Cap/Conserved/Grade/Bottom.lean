module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum

/-! The two magnetic vectors are limits of one-point states. The exact magnetic spectrum therefore excludes a hidden bottom vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Critical
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd
open Selection.Network.Flow (Spectrum)
variable {Q : FieldLaw 2} (h : Spectrum Q Δ)
local notation "K₀" => normalizedKernel Q
local notation "G₀" => magneticExtension (normalizedKernel Q)

include h in
theorem bottom : ∀ u ∈ silent G₀ Δ Δ, u = 0 := by
  intro u hu
  have hv := h.point _ (mem.mp u.property)
  have hz (i : Fin 2) : ⟪u.val,Magnet.state K₀ Δ i⟫_ℝ = 0 := by
    have ht := tendsto_const_nhds (x := u.val) |>.inner (𝕜 := ℝ) (h.system.geometry.limit i)
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [Layer.eventually_unit] with t ht
    rw [Magnet.approach,Magnet.base,Layer.normalized,_root_.smul_apply,vector_eq_state,
      flow_state h.system.geometry.conformal h.system.geometry.bounded ht _ (Magnet.leg i).good,
      real_inner_smul_right,real_inner_smul_right]
    symm
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _
      (mem_silent.mp hu (Magnet.leg i).label _ ((Magnet.leg i).good.shrink ht.1 ht.2)))
  apply Subtype.ext
  exact hv.trans (by simp only [Magnet.projection,hz,zero_smul,Finset.sum_const_zero]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
