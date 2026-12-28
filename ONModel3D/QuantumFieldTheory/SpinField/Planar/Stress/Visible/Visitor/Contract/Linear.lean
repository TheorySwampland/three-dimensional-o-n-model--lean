module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Plane.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Prefix

/-!
# Weighted sums of magnetic actions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {m : ℕ} {y : Config 2 m} {ι : Type} [Fintype ι]
    {H : ι → Config 2 m → ℝ} {F : Config 2 m → ℝ}

theorem differential_sum (hH : ∀ i, DifferentiableAt ℝ (H i) y) (w : ι → ℝ)
    (Δ : ℝ) (b : Point 2) :
    differential Δ b (fun z => ∑ i, w i * H i z) y =
      ∑ i, w i * differential Δ b (H i) y := by
  simp only [differential_eq_sum_leg,leg_sum hH,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem actions_smooth (hF : ContDiffAt ℝ ∞ F y) (Δ : ℝ) (ds : List (Point 2)) :
    ContDiffAt ℝ ∞ (actions Δ ds F) y := by
  induction ds with
  | nil => exact hF
  | cons b ds ih =>
    exact ContDiffAt.sum (s := Finset.univ) fun i _ =>
      contDiffAt_const.mul (act_smooth Δ i ih)

theorem actions_sum (hH : ∀ i, AnalyticAt ℝ (H i) y) (w : ι → ℝ)
    (Δ : ℝ) (ds : List (Point 2)) :
    actions Δ ds (fun z => ∑ i, w i * H i z) y =
      ∑ i, w i * actions Δ ds (H i) y := by
  induction ds generalizing y with
  | nil => rfl
  | cons b ds ih =>
    simp only [actions_cons]
    refine (differential_congr Δ b ?_).trans
      (differential_sum (H := fun i => actions Δ ds (H i))
        (fun i => (actions_smooth ((hH i).contDiffAt) Δ ds).differentiableAt (by simp)) w Δ b)
    filter_upwards [eventually_all.mpr (fun i => (hH i).eventually_analyticAt)] with z hz
    exact ih hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
