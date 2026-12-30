module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A converging finite reading with a nonsingular limit gives a
single family of inverse coordinates, independent of every discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Module
open scoped Topology Ring

variable {X σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {l : Filter σ} {A : σ → X →L[ℝ] X}

theorem op_limit {L : X →L[ℝ] X} (h : ∀ x, Tendsto (fun s => A s x) l (𝓝 (L x))) :
    Tendsto A l (𝓝 L) := by
  let b := finBasis ℝ X
  have hc : Continuous (b.constrL : (Fin (finrank ℝ X) → X) → (X →L[ℝ] X)) := by
    refine continuous_clm_apply.mpr fun x => ?_
    simp only [Basis.constrL_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_const.smul (continuous_apply _)
  have he (f : X →L[ℝ] X) : b.constrL (fun i => f (b i)) = f := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [Basis.constrL_apply]
    conv_rhs => rw [← b.sum_equivFun x,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  have hA : Tendsto (fun s i => A s (b i)) l (𝓝 (fun i => L (b i))) :=
    tendsto_pi_nhds.mpr fun i => h (b i)
  have ht := (hc.tendsto _).comp hA
  rw [he] at ht
  exact ht.congr fun s => he (A s)

theorem regular [l.NeBot] [CompleteSpace X] {f : X → X}
    (h : ∀ x, Tendsto (fun s => A s x) l (𝓝 (f x))) (hn : ∀ x, f x = 0 → x = 0) :
    ∃ e : X ≃L[ℝ] X, (∀ x, e x = f x) ∧
      Tendsto (fun s => (A s)⁻¹ʳ) l (𝓝 e.symm.toContinuousLinearMap) ∧
      ∀ᶠ s in l, ∀ x, A s ((A s)⁻¹ʳ x) = x := by
  let P : X →ₗ[ℝ] X :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (h (x+y))
        (((h x).add (h y)).congr fun _ => (map_add _ _ _).symm)
      map_smul' := fun c x => tendsto_nhds_unique (h (c • x))
        (((h x).const_smul c).congr fun _ => (map_smul _ _ _).symm) }
  have hi : Function.Injective P := by
    intro x y he
    apply sub_eq_zero.mp
    apply hn
    change P (x-y) = 0
    rw [map_sub,he,sub_self]
  let e := (P.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  let U : (X →L[ℝ] X)ˣ :=
    ⟨e.toContinuousLinearMap,e.symm.toContinuousLinearMap,
      ContinuousLinearMap.ext e.apply_symm_apply,ContinuousLinearMap.ext e.symm_apply_apply⟩
  have ht : Tendsto A l (𝓝 (U : X →L[ℝ] X)) := op_limit h
  refine ⟨e,fun _ => rfl,?_,?_⟩
  · have hv := (NormedRing.inverse_continuousAt U).tendsto.comp ht
    rw [Ring.inverse_unit] at hv
    exact hv
  filter_upwards [ht.eventually (Units.nhds U)] with s hs x
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hs) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
