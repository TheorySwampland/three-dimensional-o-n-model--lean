module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reduction

/-! Zero scalar defect on a complex-total family identifies the real projections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Set ClosedSubmodule UniqueCFT.Modular
open Projection.Axis (cyclic self_mem projection_cyclic defect defect_zero_iff trial_le value_standard)
open scoped Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {K : ClosedSubmodule ℝ H} {L : ClosedSubmodule ℝ E} {V : H →ₗᵢ[ℂ] E} {C : Set H}

theorem defect_zero_proj (hs : Standard K) (hu : ∀ z ∈ K, V z ∈ L)
    (hd : Dense (Submodule.span ℂ C : Set H)) (hz : ∀ x ∈ C, defect V K L x = 0)
    (x : H) : proj L (V x) = V (proj K x) := by
  obtain ⟨S,rfl⟩ := hs
  have he (y : H) (hy : y ∈ C) (c : ℂ) :
      proj L (V (c • y)) = V (proj S.toClosedSubmodule (c • y)) := by
    refine projection_cyclic hu (Eventually.frequently ?_)
      ((cyclic S y).smul_mem c (self_mem S y))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp := one_pos.trans (show 1 < t from ht)
    intro a b hab
    exact (trial_le _ hp hab).trans_eq
      (((defect_zero_iff hu).mp (hz y hy) t hp).trans (value_standard S y hp))
  let U := V.toContinuousLinearMap.restrictScalars ℝ
  exact Projection.eq_of_complex_span ((proj L).comp U) (U.comp (proj S.toClosedSubmodule)) hd
    (fun y hy => by
      change proj L (V y) = V (proj S.toClosedSubmodule y)
      simpa only [one_smul] using he y hy (1 : ℂ)) (fun y hy => he y hy Complex.I) x

theorem projection_sympl (hp : ∀ x, proj L (V x) = V (proj K x))
    {y : H} (hy : y ∈ K.symplComp) : V y ∈ L.symplComp := by
  have hK := proj_eq_self.mpr hy
  rw [ClosedSubmodule.symplComp, proj_perp] at hK
  have he := hp (Complex.I • y)
  rw [map_smul, proj_I, proj_I, sub_eq_self.mp hK, smul_zero, map_zero] at he
  have hL := (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  rw [← proj_eq_self, ClosedSubmodule.symplComp, proj_perp, hL, sub_zero]

theorem defect_zero_sympl (hs : Standard K) (hu : ∀ z ∈ K, V z ∈ L)
    (hd : Dense (Submodule.span ℂ C : Set H)) (hz : ∀ x ∈ C, defect V K L x = 0)
    {y : H} (hy : y ∈ K.symplComp) : V y ∈ L.symplComp :=
  projection_sympl (defect_zero_proj hs hu hd hz) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
