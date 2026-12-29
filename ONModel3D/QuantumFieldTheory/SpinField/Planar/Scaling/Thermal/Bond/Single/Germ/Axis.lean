module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Positive

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear

/-! Bring an arbitrary directed nearest bond to the first coordinate at
the origin. The exterior test is transported with its full spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open Stress.Fixed (integral_signedPermutation)
open Heated.Exterior.Rotation (perm turn)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open NonGaussian.Threshold (reflected)

def toEdge (e : LatticeBond) (σ : SpinConfiguration 2) :=
  shift e.1 σ ∘ turn e.2

def frame (e : LatticeBond) (Y : Infrared.Observable) : Infrared.Observable :=
  ⟨fun σ => Y (shift (-e.1) (σ ∘ turn e.2)),Y.continuous.comp
    ((continuous_shift _).comp (continuous_pi fun x => continuous_apply (turn e.2 x)))⟩

theorem frame_cancel (e : LatticeBond) (Y : Infrared.Observable) (σ : SpinConfiguration 2) :
    frame e Y (toEdge e σ) = Y σ := by
  change Y (shift (-e.1) (toEdge e σ ∘ turn e.2)) = Y σ
  apply congrArg Y
  funext x
  change σ (e.1 + turn e.2 (turn e.2 (-e.1 + x))) = σ x
  apply congrArg σ
  funext i
  simp [turn,signedPermutation,Stress.direction,perm]

theorem toEdge_bond (e : LatticeBond) (σ : SpinConfiguration 2) :
    bondValue 2 (0,0) (toEdge e σ) = bondValue 2 e σ := by
  rw [toEdge,Heated.Exterior.Rotation.bond]
  simp only [bondValue_apply,shift,target,zero_add,add_zero]

theorem toEdge_mean (hν : IsFreeBoundaryState betaChi ν) (e : LatticeBond) (X : Infrared.Observable) :
    (∫ σ, X (toEdge e σ) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  have he := integral_signedPermutation (reflected hν).1.cubic
    (perm e.2) (fun _ => true) X.continuous.measurable
  refine Eq.trans ?_ he
  exact Stress.Fixed.integral_translate hν e.1 (X := fun σ => X (σ ∘ turn e.2))
    (X.continuous.comp (continuous_pi fun i => continuous_apply (turn e.2 i))).measurable

theorem frame_cov (hν : IsFreeBoundaryState betaChi ν) (e : LatticeBond) (Y : Infrared.Observable) :
    mixedCov ν (bondValue 2 e) Y =
      mixedCov ν (bondValue 2 (0,0)) (frame e Y) := by
  have hh := toEdge_mean hν e (bondValue 2 (0,0) * frame e Y)
  simp only [ContinuousMap.mul_apply,toEdge_bond,frame_cancel] at hh
  have hb := toEdge_mean hν e (bondValue 2 (0,0))
  have hf := toEdge_mean hν e (frame e Y)
  simp only [toEdge_bond] at hb
  simp only [frame_cancel] at hf
  rw [mixedCov_sub,mixedCov_sub,← hh,← hb,← hf]

def rms (ν : Bond.State) (Y : Infrared.Observable) := ‖ContinuousMap.toLp 2 ν.toMeasure ℝ Y‖

theorem frame_norm (hν : IsFreeBoundaryState betaChi ν) (e : LatticeBond) (Y : Infrared.Observable) :
    rms ν (frame e Y) = rms ν Y := by
  have hh := toEdge_mean hν e (frame e Y * frame e Y)
  simp only [ContinuousMap.mul_apply,frame_cancel] at hh
  unfold rms
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp,
    ContinuousMap.inner_toLp]
  simpa only [starRingEnd_apply,star_trivial] using hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
