module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Split

/-! The split square realizes the full space of square-integrable
interior waves. Simple sections give a dense family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open ContinuousLinearMap (toSpanSingleton toSpanSingletonLIE)

variable (S : Mask h)

def combine (f : Test (Rim S)) (g : Test (Core S)) : Test (Patch h) :=
  ⟨fun x => f (separate S x).1 * g (separate S x).2,
    (f.continuous.comp (separate S).continuous.fst).mul
      (g.continuous.comp (separate S).continuous.snd)⟩

theorem slice_combine (f : Test (Rim S)) (g : Test (Core S)) (z : Outer S) :
    slice S (combine S f g) z = f z • g := by
  ext x
  change f (separate S ((separate S).symm (z,x))).1 *
    g (separate S ((separate S).symm (z,x))).2 = f z * g x
  rw [Homeomorph.apply_symm_apply]

def tensor : Space S →L[ℝ] Plane (Rim S) →L[ℝ] Ensemble S :=
  (toSpanSingletonLIE ℝ (Space S)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL₂
    2 (prior (Rim S))

theorem split_combine (f : Test (Rim S)) (g : Test (Core S)) :
    split S (lift (combine S f g)) = tensor S (lift g) (lift f) := by
  apply Lp.ext
  filter_upwards [split_lift_ae S (combine S f g),
    (show ⇑(lift f) =ᵐ[prior (Rim S)] f from ContinuousMap.coeFn_toLp _ _),
    (toSpanSingleton ℝ (lift g)).coeFn_compLp (lift f)] with z hz hf hg
  rw [hz,slice_combine,map_smul]
  change _ = (toSpanSingleton ℝ (lift g)).compLp (lift f) z
  rw [hg,ContinuousLinearMap.toSpanSingleton_apply]
  exact congrArg (· • lift g) hf.symm

theorem tensor_mem (x : Space S) (y : Plane (Rim S)) :
    tensor S x y ∈ Set.range (split S) := by
  have hc := (split S).isometry.isClosedEmbedding.isClosed_range
  refine dense.induction_on (p := fun z => tensor S x z ∈ Set.range (split S)) y
    (hc.preimage (tensor S x).continuous) fun f => ?_
  refine dense.induction_on (p := fun z => tensor S z (lift f) ∈ Set.range (split S)) x
    (hc.preimage ((tensor S).continuous.clm_apply continuous_const)) fun g => ?_
  exact ⟨_,split_combine S f g⟩

theorem onto : Surjective (split S) := by
  refine Lp.induction (by norm_num) (fun v : Ensemble S => v ∈ Set.range (split S)) ?_ ?_
    (split S).isometry.isClosedEmbedding.isClosed_range
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst,indicatorConstLp_eq_toSpanSingleton_compLp]
    exact tensor_mem S c _
  · rintro f g hf hg _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [map_add,hx,hy]⟩

def isometry : Square.Space h ≃ₗᵢ[ℝ] Ensemble S :=
  LinearIsometryEquiv.ofSurjective (split S) (onto S)

theorem isometry_apply (x : Square.Space h) : isometry S x = split S x := rfl

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
