module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Orthogonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center

/-! # Transport an annular replacement to each lattice bond axis

Swap the first and the requested spatial coordinate in every test.
The lattice mesh, the probe normalization and the sign of the
centered heat reading can all be kept fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Critical.Interaction MeasureTheory NonGaussian StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Stress Stress.Fixed
open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Transformation.Similarity (rigid rigid_apply)

namespace Rotation

variable (d : Fin 3)

def perm := Equiv.swap d (0 : Fin 3)

def turn : Equiv.Perm Site where
  toFun := signedPermutation (perm d) (direction ∘ fun _ => true)
  invFun := signedPermutation (perm d) (direction ∘ fun _ => true)
  left_inv x := by funext i; simp [signedPermutation,perm,direction]
  right_inv x := by funext i; simp [signedPermutation,perm,direction]

def swapTest : SpinTest 2 →L[ℝ] SpinTest 2 :=
  rigid (cubeMatrix (perm d) (fun _ => true))
    (Construction.Mesh.Chain.cube_ortho _ _) 0

theorem swapTest_apply (f : SpinTest 2) (x : Point 2) :
    swapTest d f x = f (x ∘ perm d) := by
  rw [swapTest,rigid_apply,add_zero]
  refine congrArg f ?_
  funext i
  simp [cubeMatrix,Matrix.mulVec,dotProduct,ite_mul,direction]

def window (F : Bond.Test) : Bond.Test :=
  F.compContinuous ⟨_,((swapTest d).precomp ℝ).continuous⟩

theorem annular {a : ℝ} {F : Bond.Test} (hF : Bond.Annular a F) :
    Bond.Annular a (window d F) := by
  intro ω τ he
  apply hF
  intro g hg
  refine he (swapTest d g) fun x hx => ?_
  rw [swapTest_apply]
  have hr : Critical.Interaction.radius (x ∘ perm d) = Critical.Interaction.radius x :=
    congrArg Real.sqrt (Equiv.sum_comp (perm d) (fun i => x i ^ 2))
  exact hg _ (by rwa [hr])

theorem sample (ν : Bond.State) {S : LatticeFamily} (hS : IsRawField S)
    (p : RealTest) (a : Spacing) (F : Bond.Test) (σ : SpinConfiguration 2) :
    Bond.sample ν hS p a (window d F) σ =
      Bond.sample ν hS p a F (σ ∘ turn d) := by
  let z := probeUnit ν S p
  let M (σ : SpinConfiguration 2) := (z a).val • S a σ
  suffices h : (M σ).comp (swapTest d) = M (σ ∘ turn d) from congrArg F h
  apply ContinuousLinearMap.ext
  intro g
  let ht := ((lattice_scaled hS z) a).2
  have hh := (turn d).hasSum_iff.mpr (ht σ (swapTest d g))
  refine (hh.congr_fun ?_).unique (ht (σ ∘ turn d) g)
  intro x
  have he : (fun i => a.val * (((turn d) x i : ℤ) : ℝ)) ∘ perm d =
      (fun i => a.val * (x i : ℝ)) := by
    funext i
    simp [turn,signedPermutation,direction,perm]
  simp only [Function.comp_apply,swapTest_apply,he]

theorem bond (σ : SpinConfiguration 2) :
    bondValue 2 (0,0) (σ ∘ turn d) = bondValue 2 (0,d) σ := by
  have h₀ : turn d 0 = 0 := by funext i; simp [turn,signedPermutation]
  have h₁ : turn d (Pi.single 0 1) = Pi.single d 1 := by
    funext i
    have he : perm d i = 0 ↔ i = d :=
      ⟨fun h => (perm d).injective (h.trans (Equiv.swap_apply_left d 0).symm),
       fun h => h.symm ▸ Equiv.swap_apply_left d 0⟩
    simp [turn,signedPermutation,direction,Pi.single_apply,he]
  simp only [bondValue_apply,Function.comp_apply,target,zero_add,h₀,h₁]

end Rotation

open Rotation (turn)

variable {ν : Bond.State} {S : LatticeFamily}

theorem rotate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (d : Fin 3) {a : ℝ} {F : Bond.Test} (hF : Bond.Annular a F) :
    ∃ G : Bond.Test, Bond.Annular a G ∧ ∀ n (hn : 0 < n) k,
      prediction (residual ν hS p n hn d G) k = prediction (residual ν hS p n hn 0 F) k := by
  refine ⟨Rotation.window d F,Rotation.annular d hF,fun n hn k => ?_⟩
  have he : readings ν (bondValue 2 (0,d)) = readings ν (bondValue 2 (0,0)) := by
    have hh := integral_signedPermutation (Threshold.reflected hν).1.cubic
      (Rotation.perm d) (fun _ => true) (bondValue 2 (0,0)).continuous.measurable
    change (∫ σ, bondValue 2 (0,0) (σ ∘ turn d) ∂ν.toMeasure) = _ at hh
    exact (integral_congr_ae (.of_forall fun σ => (Rotation.bond d σ).symm)).trans hh
  rw [← prediction_signedPermutation (residual ν hS p n hn 0 F) k
    (Rotation.perm d) (fun _ => true)]
  apply congrArg (prediction · k)
  funext σ
  change _ = residual ν hS p n hn 0 F (σ ∘ turn d)
  rw [residual,residual,he,Rotation.sample,Rotation.bond]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
