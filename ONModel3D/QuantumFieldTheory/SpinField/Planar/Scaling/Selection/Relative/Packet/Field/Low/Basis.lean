module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Basis

/-! Resolve the complete invariant low test by finitely many readings.
Keep an orthonormal basis on the critical eigenspace. Below it one
may test all projected modes, even when a group average vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical Stress
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Annulus.Symmetry (fixed fixedEigen)
open scoped RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

private theorem from_columns {I : Type} [Fintype I] (V : Submodule ℝ (space Q Δ))
    (B : OrthonormalBasis I ℝ V) (z : space Q Δ)
    (hz : ∀ i, ⟪z,(B i).val⟫ = 0) : z ∈ Vᗮ := by
  refine (V.mem_orthogonal' z).mpr fun x hx => ?_
  have he : ∑ i, B.repr ⟨x,hx⟩ i • (B i).val = x := by
    simpa only [map_sum,map_smul] using! congrArg V.subtype (B.sum_repr ⟨x,hx⟩)
  rw [← he,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right,hz,mul_zero]

open Annulus.Symmetry (average average_stable average_mem inner_average action_eigen
  mem_eigen fixedEigen_finite)
open Stress.Multiple.Expansion (modes)

theorem basis (s : Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) :
    ∃ (r l : ℕ) (w : Fin r → space Q Δ) (y : Fin l → space Q Δ) (d : Fin l → ℝ),
      (∀ i, w i ∈ fixedEigen s ho 3) ∧ Orthonormal ℝ w ∧
      (∀ i, 0 ≤ d i ∧ d i < 3 ∧ y i ∈ fixedEigen s ho (d i)) ∧
      (∀ z ∈ fixed s ho, (∀ i, ⟪z,w i⟫ = 0) → (∀ i, ⟪z,y i⟫ = 0) → z ∈ (band Q Δ)ᗮ) := by
  have := fixedEigen_finite s ho 3
  let C := fixedEigen s ho 3
  let W := stdOrthonormalBasis ℝ C
  let D := modes s.geometry.conformal s.geometry.bounded (s.finite 3)
  let I := {i // D.degree i < 3}
  let j := (Fintype.equivFin I).symm
  let Y (i) := average s ho (D.basis i).val
  have hY (i) : Y i ∈ fixedEigen s ho (D.degree i) :=
    ⟨average_stable s ho (action_eigen s ho _) (mem_eigen.mpr (D.law i)),average_mem s ho _⟩
  refine ⟨Module.finrank ℝ C,Fintype.card I,fun i => (W i).val,fun k => Y (j k).val,
    fun k => D.degree (j k).val,fun i => (W i).property,
    W.orthonormal.comp_linearIsometry C.subtypeₗᵢ,
    fun k => ⟨(D.range _).1,(j k).property,hY _⟩,?_⟩
  intro z hz hw hy
  have hc : z ∈ Cᗮ := from_columns C W z hw
  refine from_columns (band Q Δ) D.basis z fun i => ?_
  have hv : ⟪z,Y i⟫ = 0 := by
    rcases (D.range i).2.eq_or_lt with hi | hi
    · have hf := hY i
      rw [hi] at hf
      exact C.inner_left_of_mem_orthogonal hf hc
    obtain ⟨u,hu⟩ := j.surjective ⟨i,hi⟩
    have ht : ⟪z,Y (j u).val⟫ = 0 := hy u
    have hu' : (j u).val = i := congrArg Subtype.val hu
    rwa [hu'] at ht
  rw [real_inner_comm,inner_average s ho _ hz,real_inner_comm] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
