module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Axis

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Support

/-! An original nearest-neighbour covariance only reads the true ball
wall. This bound uses the actual translated and permuted reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open Heated.Exterior.Rotation (turn perm)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open NonGaussian.Height (point)

theorem frame_square (d : Fin 3) (x : Site) :
    turn d (turn d x) = x := by
  funext i
  simp [turn,signedPermutation,Stress.direction,perm]

theorem frame_radius (d : Fin 3) (x : Site) : ‖point (turn d x)‖ = ‖point x‖ := by
  have hh := Equiv.sum_comp (perm d) (fun i => (x i:ℝ)^2)
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp [point,turn,signedPermutation,Stress.direction,perm,Real.norm_eq_abs,sq_abs] at hh ⊢
  exact congrArg Real.sqrt hh

theorem point_diff (x y : Site) : point (x-y) = point x - point y := by
  ext i
  simp [point]

def detached (e : LatticeBond) (r : ℝ) (Y : Infrared.Observable) : Prop :=
  ∀ σ τ : SpinConfiguration 2, (∀ x, ‖point (x-e.1)‖ ≥ r → σ x = τ x) → Y σ = Y τ

theorem frame_exterior {Y : Infrared.Observable} {e : LatticeBond} {r : ℝ}
    (h : detached e r Y) (σ : SpinConfiguration 2) (η : Pattern 2 (ball r)) :
    frame e Y (fillRegion (ball r) σ η) = frame e Y σ := by
  refine h _ _ fun x hx => ?_
  have hm : turn e.2 (-e.1 + x) ∉ ball r := by
    rw [mem_ball,frame_radius,neg_add_eq_sub]
    exact not_lt.mpr hx
  exact (show fillRegion (ball r) σ η (turn e.2 (-e.1 + x)) =
    σ (turn e.2 (-e.1 + x)) from dite_eq_right hm)

theorem edge_bound (hν : IsFreeBoundaryState betaChi ν) {Y : Infrared.Observable}
    {e : LatticeBond} {r : ℝ} (h : detached e r Y) :
    mixedCov ν (bondValue 2 e) Y ≤ D ν r * rms ν Y := by
  rw [frame_cov hν,← frame_norm hν e Y]
  let V : Vector ν := ContinuousMap.toLp 2 ν.toMeasure ℝ (frame e Y)
  have hh : mixedCov ν (bondValue 2 (0,0)) (frame e Y) = ⟪V,P ν r 0⟫_ℝ := by
    unfold V
    rw [mixedCov,show Infrared.center ν (bondValue 2 (0,0)) = Unit.U ν 0 by rfl,
      exterior_pair hν _ _ _ (frame_exterior h),P,ContinuousMap.inner_toLp]
    simp only [starRingEnd_apply,star_trivial,wall_origin]
  rw [hh,mul_comm]
  exact (real_inner_le_norm _ (P ν r 0)).trans_eq (by rw [norm_P hν]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
