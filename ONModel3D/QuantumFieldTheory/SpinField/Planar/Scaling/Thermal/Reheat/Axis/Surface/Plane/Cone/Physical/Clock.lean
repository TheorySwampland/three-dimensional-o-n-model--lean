module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.DenseHeat
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Clock

/-! Strictly positive heat has dense range in the physical sector.
An operator commuting with all positive heat times also commutes
with the analytic continuation of the clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Complex
open scoped ComplexConjugate

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

/-- The physical sector has dense range at each strictly positive heat time. -/
theorem time_dense {s : ℝ} (hs : 0 < s) :
    DenseRange (time b hv ht ((s : ℂ) * I)) := by
  let J := (inject b hv ht).toContinuousLinearMap
  let z : ℂ := (s : ℂ) * I
  let T := (clock b t).dynamics V z
  let A := time b hv ht z
  have hz : 0 ≤ z.im := by simpa [z] using hs.le
  have hT : star T = T := by
    simpa only [T, z, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg] using
      ((clock b t).dynamics_star V hz).symm
  have hA : star A = A := by
    simpa only [A, z, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg] using
      (time_star b hv ht hz).symm
  have hJ : Function.Surjective J.adjoint := by
    intro x
    refine ⟨J x, ?_⟩
    exact congrArg (fun C : Hilbert b hv ht →L[ℂ] Hilbert b hv ht => C x)
      (inject b hv ht).adjoint_comp_self
  have he : T.comp J = J.comp A :=
    ContinuousLinearMap.ext fun x => inject_time b hv ht hz x
  have he' := congrArg ContinuousLinearMap.adjoint he
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint T, ← ContinuousLinearMap.star_eq_adjoint A, hT, hA] at he'
  have hd := hJ.denseRange.comp ((clock b t).dense_heat V hs) J.adjoint.continuous
  change Dense (Set.range A)
  refine Dense.mono ?_ hd
  rintro _ ⟨y, rfl⟩
  exact ⟨J.adjoint y, congrArg (fun C : (clock b t).regular V →L[ℂ] Hilbert b hv ht => C y) he'.symm⟩

theorem time_unitary (s : ℝ) :
    time b hv ht (s : ℂ) ∈ unitary (Hilbert b hv ht →L[ℂ] Hilbert b hv ht) := by
  have hs : 0 ≤ (s : ℂ).im := by simp
  have hn : 0 ≤ (-(s : ℂ)).im := by simp
  have hstar : time b hv ht (-(s : ℂ)) = star (time b hv ht (s : ℂ)) := by
    simpa only [conj_ofReal] using time_star b hv ht hs
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [← hstar, ← time_add b hv ht hn hs, neg_add_cancel, time_zero]
  · rw [← hstar, ← time_add b hv ht hs hn, add_neg_cancel, time_zero]

namespace Cone.Physical

open Recovery.Plane.Cone.Physical (upper_zero_of_heat)

theorem clock_commute
    {A : Hilbert b hv ht →L[ℂ] Hilbert b hv ht}
    (h : ∀ s : ℝ, 0 < s → Commute A (time b hv ht ((s : ℂ)*I)))
    {z : ℂ} (hz : 0 ≤ z.im) : Commute A (time b hv ht z) := by
  show A * time b hv ht z = time b hv ht z * A
  apply ContinuousLinearMap.ext
  intro x
  change A (time b hv ht z x) = time b hv ht z (A x)
  apply ext_inner_left ℂ
  intro y
  let f (w : ℂ) := ⟪A.adjoint y,time b hv ht w x⟫_ℂ -
    ⟪y,time b hv ht w (A x)⟫_ℂ
  have hd : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} :=
    (time_holomorphic b hv ht (A.adjoint y) x).sub
      (time_holomorphic b hv ht y (A x))
  have hc : ContinuousOn f {w : ℂ | 0 ≤ w.im} :=
    ((innerSL ℂ (A.adjoint y)).continuous.comp_continuousOn
      (time_continuous b hv ht x)).sub
      ((innerSL ℂ y).continuous.comp_continuousOn (time_continuous b hv ht (A x)))
  have hh (s : ℝ) (hs : 0 < s) : f ((s : ℂ)*I) = 0 := by
    have he : A (time b hv ht ((s : ℂ)*I) x) =
        time b hv ht ((s : ℂ)*I) (A x) :=
      DFunLike.congr_fun (h s hs).eq x
    dsimp only [f]
    rw [ContinuousLinearMap.adjoint_inner_left,he,sub_self]
  apply sub_eq_zero.mp
  simpa only [f,ContinuousLinearMap.adjoint_inner_left] using upper_zero_of_heat hd hc hh hz

end Cone.Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
