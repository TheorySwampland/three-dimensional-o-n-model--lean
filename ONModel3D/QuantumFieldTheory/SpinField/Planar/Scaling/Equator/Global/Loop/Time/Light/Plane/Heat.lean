module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.DenseHeat

/-! # Heat and real time in the physical Hilbert realization -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory Complex
open scoped Topology ComplexConjugate
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Ultra

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
  (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
  (ht : Tendsto t U atTop)

/-- The physical sector has dense range at each strictly positive heat time. -/
theorem time_dense {s : ℝ} (hs : 0 < s) :
    DenseRange (time hν hv ht ((s : ℂ) * I)) := by
  let J := (inject hν hv ht).toContinuousLinearMap
  let z : ℂ := (s : ℂ) * I
  let T := (clock hν t).dynamics V z
  let A := time hν hv ht z
  have hz : 0 ≤ z.im := by simpa [z] using hs.le
  have hT : star T = T := by
    simpa only [T, z, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg] using
      ((clock hν t).dynamics_star V hz).symm
  have hA : star A = A := by
    simpa only [A, z, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg] using
      (time_star hν hv ht hz).symm
  have hJ : Function.Surjective J.adjoint := by
    intro x
    refine ⟨J x, ?_⟩
    exact congrArg (fun C : Hilbert hν hv ht →L[ℂ] Hilbert hν hv ht => C x)
      (inject hν hv ht).adjoint_comp_self
  have he : T.comp J = J.comp A :=
    ContinuousLinearMap.ext fun x => inject_time hν hv ht hz x
  have he' := congrArg ContinuousLinearMap.adjoint he
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint T, ← ContinuousLinearMap.star_eq_adjoint A, hT, hA] at he'
  have hd := hJ.denseRange.comp ((clock hν t).dense_heat V hs) J.adjoint.continuous
  change Dense (Set.range A)
  refine Dense.mono ?_ hd
  rintro _ ⟨y, rfl⟩
  exact ⟨J.adjoint y, congrArg (fun C : (clock hν t).regular V →L[ℂ] Hilbert hν hv ht => C y) he'.symm⟩

theorem time_unitary (s : ℝ) :
    time hν hv ht (s : ℂ) ∈ unitary (Hilbert hν hv ht →L[ℂ] Hilbert hν hv ht) := by
  have hs : 0 ≤ (s : ℂ).im := by simp
  have hn : 0 ≤ (-(s : ℂ)).im := by simp
  have hstar : time hν hv ht (-(s : ℂ)) = star (time hν hv ht (s : ℂ)) := by
    simpa only [conj_ofReal] using time_star hν hv ht hs
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [← hstar, ← time_add hν hv ht hn hs, neg_add_cancel, time_zero]
  · rw [← hstar, ← time_add hν hv ht hs hn, add_neg_cancel, time_zero]

/-- The ambient evolution intertwines the physical dynamics with its realization. -/
theorem realize_time {z : ℂ} (hz : 0 ≤ z.im) (x : Hilbert hν hv ht) :
    (clock hν t).evolution V z (realize hν hv ht x) =
      realize hν hv ht (time hν hv ht z x) := by
  change (clock hν t).evolution V z (inject hν hv ht x).val =
    (inject hν hv ht (time hν hv ht z x)).val
  rw [← (clock hν t).dynamics_apply V hz, inject_time hν hv ht hz]

/-- After strictly positive heat evolution, the ambient action of a supported
observable agrees with its observation on the physical Hilbert space. -/
theorem observe_heat {s : ℝ} (hs : 0 < s) (X : operators Wave.Layer) (x : Hilbert hν hv ht)
    {P : Patch} (hP : Framed V t P) (hX : Wave.On V P X) :
    (clock hν t).evolution V ((s : ℂ) * I) (operator V X (realize hν hv ht x)) =
      realize hν hv ht (time hν hv ht ((s : ℂ) * I) (observe hν hv ht X x)) := by
  have hz : 0 < ((s : ℂ) * I).im := by simpa using hs
  rw [← realize_time hν hv ht hz.le]
  change (clock hν t).evolution V ((s : ℂ) * I) (operator V X (inject hν hv ht x).val) =
    (clock hν t).evolution V ((s : ℂ) * I) (inject hν hv ht (observe hν hv ht X x)).val
  rw [← inject_observe hν hv ht hP hX x, (clock hν t).compress_apply]
  exact ((clock hν t).evolution_project V hz (operator V X (inject hν hv ht x).val)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
