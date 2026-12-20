module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeEdge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVICanonicalSpectrum
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Labelled specialization of OSReconstruction, Chapter VI
EuclideanWardSource (ModularPhysics contributors, Apache-2.0).
Full Schwartz invariance of the moment supplies a single reduced
functional that can be differentiated at every compact source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv

variable {N : ℕ+} {k : ℕ} {M : MomentFamily N} {A : OSIITimeContinuationStage 2 k}

def reducedMoment (M : MomentFamily N) (l : Fin (k+1) → Fin N) : Test 2 k →L[ℂ] ℂ :=
  (M (k+1) l).comp (BHW.reducedTestLift k 2 (BHW.normalizedCutoffOfBump 2).toSchwartz)

theorem reducedMoment_factors (hos : IsOSMultiplet M) (l : Fin (k+1) → Fin N)
    (f : Test 2 (k+1)) :
    M (k+1) l f = reducedMoment M l (diffVarReduction 2 k f) := by
  obtain ⟨T,hT⟩ := exists_diffVar_distribution_fixed 2 k (W := M (k+1) l)
    (M (k+1) l).continuous ⟨(M (k+1) l).map_add,(M (k+1) l).map_smul⟩
    (fun a f g hfg => (hos.euclidean _ l 1 a (by simp) f g (by
      intro x
      simp only [Matrix.one_mulVec]
      exact hfg x)).symm)
  rw [reducedMoment,ContinuousLinearMap.comp_apply,hT,hT,diffVarReduction_reducedTestLift]

theorem reducedMoment_rotate (hos : IsOSMultiplet M) (l : Fin (k+1) → Fin N)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (hd : R.det = 1)
    (φ : Test 2 k) :
    reducedMoment M l (osiiEuclideanRotateSchwartz R hR φ) = reducedMoment M l φ := by
  let χ := BHW.normalizedCutoffOfBump 2
  let f := BHW.reducedTestLift k 2 χ.toSchwartz φ
  have hRt : R.transpose.transpose * R.transpose = 1 := by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mpr hR
  have he : M (k+1) l (osiiEuclideanRotateSchwartz R hR f) = M (k+1) l f := by
    apply hos.euclidean _ _ R.transpose 0 hRt
    intro x
    simp only [osiiEuclideanRotateSchwartz_apply,add_zero]
  dsimp only [f] at he
  rw [osiiEuclideanRotateSchwartz_reducedTestLift R hR hd,reducedMoment_factors hos l,
    diffVarReduction_reducedTestLift] at he
  exact he

theorem reducedMoment_ward (hos : IsOSMultiplet M) (l : Fin (k+1) → Fin N)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) (hY : Y.transpose = -Y) (φ : Test 2 k) :
    reducedMoment M l (linearVectorFieldCLM (osiiDiagonalRealMatrixCLM Y) φ) = 0 := by
  let T := reducedMoment M l
  let B := linearVectorFieldCLM (osiiDiagonalRealMatrixCLM (k := k) Y)
  refine (SchwartzMap.dense_hasCompactSupport (E := Config 2 k) (F := ℂ)).induction ?_
    (isClosed_eq (T.comp B).continuous continuous_const) φ
  intro f hf
  let e := osiiEuclideanSkewFlow (k := k) Y hY
  have hconst : (fun t : ℝ => T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (e t) f)) =
      fun _ => T f := by
    funext t
    let R := NormedSpace.exp (t • Y)
    have ht : R.transpose.transpose * R.transpose = 1 := by
      simpa only [Matrix.transpose_transpose] using
        mul_eq_one_comm.mpr (osiiEuclidean_exp_skew_orthogonal Y hY t)
    have hd : R.transpose.det = 1 := by
      rw [Matrix.det_transpose]
      exact osiiEuclidean_exp_skew_det_one Y hY t
    have he : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (e t) f =
        osiiEuclideanRotateSchwartz R.transpose ht f := by
      ext x
      rw [osiiEuclideanRotateSchwartz_apply,Matrix.transpose_transpose]
      rfl
    rw [he]
    exact reducedMoment_rotate hos l _ ht hd f
  have hd := hasDerivAt_compactLinearAction_pairing T e (contDiff_osiiEuclideanSkewFlow Y hY)
    (continuous_osiiEuclideanSkewFlow_symm Y hY) f hf 0 (B f)
    (hasDerivAt_schwartz_osiiEuclideanSkewFlow_zero Y hY f)
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (T f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
