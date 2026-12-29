module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Extension
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The lower and upper real localization tests determine the modular
motion of the embedded spectral vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open Complex Filter UniqueCFT.Modular UniqueCFT.Modular.Inclusion ClosedSubmodule
open Projection.Scalar
open scoped Real Topology InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {v w : ℝ → H} {C : ℝ} {S : StandardSubspace E} {J : H →ₗᵢ[ℂ] E}

theorem identify (hv : ∀ t, ‖v t‖ ≤ C) (hw : ∀ t, ‖w t‖ ≤ C)
    (hl : ∀ t, J (v t) ∈ S.toClosedSubmodule)
    (hu : ∀ t, J (w t) ∈ S.toClosedSubmodule.symplComp)
    (h : ∀ x : H, ∃ (X : ℕ → H) (A : ℕ → ℂ → ℂ),
      Tendsto X atTop (𝓝 x) ∧ ∀ n, Sample v w (X n) (A n)) (s : ℝ) :
    motion S s (J (v 0)) = J (v s) := by
  have he (x : S.toClosedSubmodule.toSubmodule) :
      ∃ f : ℂ → ℂ, Entry (fun t => J (v t)) x.val f := by
    let y := J.toContinuousLinearMap.adjoint x.val
    obtain ⟨X,A,hX,hA⟩ := h y
    obtain ⟨f,hf⟩ := limit hA hv hw hX
    have hb (z : ℂ) (hz : z ∈ Borchers.strip) : ‖f z‖ ≤ ‖y‖ * C :=
      le_of_tendsto_of_tendsto (hf.tendsto_at hz).norm (hX.norm.mul_const C)
        (.of_forall fun n => (hA n).boundary hv hw hz)
    refine ⟨f,(hf.mono (Borchers.interior_le.trans Borchers.punctured_le)).tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun n => (hA n).hol.differentiableOn) Borchers.interior_open,
      hf.continuousOn (.of_forall fun n => (hA n).hol.continuous.continuousOn), ⟨_,hb⟩,?_,?_⟩
    · intro t
      have heq : f t = ⟪y,v t⟫_ℂ := tendsto_nhds_unique (hf.tendsto_at (base_point t))
        ((hX.inner tendsto_const_nhds).congr fun n => (hA n).lower t |>.symm)
      exact heq.trans (J.toContinuousLinearMap.adjoint_inner_left _ _)
    · intro t
      have heq : f (t + π * I) = ⟪y,w t⟫_ℂ := tendsto_nhds_unique (hf.tendsto_at (top_point t))
        ((hX.inner tendsto_const_nhds).congr fun n => (hA n).upper t |>.symm)
      rw [heq,show ⟪y,w t⟫_ℂ = ⟪x.val,J (w t)⟫_ℂ from
        J.toContinuousLinearMap.adjoint_inner_left _ _]
      exact mem_symplComp_iff.mp (hu t) _ x.property
  choose A hA using he
  obtain ⟨_,hb,_⟩ := Projection.Scalar.extend (S := S) (b := id) denseRange_id hl
    (fun t => (J.norm_map _).trans_le (hv t)) hA
  exact (hb.motion_eq s).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
