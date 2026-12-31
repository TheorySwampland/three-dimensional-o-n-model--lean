module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low.Chart

/-! Choose magnetic labels whose orthogonal projections are exactly an orthonormal basis of the requested finite space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Rank

open Filter Network.Flow
open Network.Flow.Cut (Combination probe synth synth_apply weighted)
open scoped Topology Classical


variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {m : ℕ} {M p d D : ℝ}


abbrev size (U : Submodule ℝ (Hall K Δ)) := Module.finrank ℝ U

def Normal (U : Submodule ℝ (Hall K Δ)) [FiniteDimensional ℝ U]
    (x : Fin m → Combination) : Prop :=
  ((probe (labels K Δ ∘ x)).comp U.starProjection).comp (synth (labels K Δ ∘ x)) = 1

theorem normal (U : Submodule ℝ (Hall K Δ)) [FiniteDimensional ℝ U] :
    ∃ x : Fin (size U) → Combination, Normal U x := by
  let L := U.orthogonalProjectionOnto.toLinearMap.comp (labels K Δ)
  have hs : Function.Surjective L := by
    intro y
    have he : U.orthogonalProjectionOnto y.val ∈ L.range :=
      closure_minimal (show Set.range (labels K Δ) ⊆
        U.orthogonalProjectionOnto ⁻¹' (L.range : Set U) from by
          rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩)
        (L.range.isClosed_of_finiteDimensional.preimage U.orthogonalProjectionOnto.continuous)
        (point_dense K Δ y.val)
    rw [U.orthogonalProjectionOnto_mem_subspace_eq_self] at he
    exact he
  let e := stdOrthonormalBasis ℝ U
  choose x hx using fun i => hs (e i)
  have ht (i) : U.starProjection (labels K Δ (x i)) = (e i).val := congrArg Subtype.val (hx i)
  refine ⟨x,?_⟩
  unfold Normal
  apply matrix_ext
  intro i j
  rw [Cut.step_entry,Function.comp_apply,Function.comp_apply,ht]
  have hf : ⟪labels K Δ (x i),(e j).val⟫ = ⟪e i,e j⟫ := by
    rw [← Submodule.starProjection_eq_self_iff.mpr (e j).property,
      ← U.inner_starProjection_left_eq_right,ht]
    rfl
  rw [hf,orthonormal_iff_ite.mp e.orthonormal,entry_apply]
  simp [Pi.single_apply]

end Rank

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
