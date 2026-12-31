module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Plane
import Mathlib.Tactic.FinCases

/-! A scalar matrix element on the lattice, with the slit on
either side of the stress insertion. The action on the input
side of a future insertion is the adjoint slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (reindex lower upper)
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open Selection.Network.Eliminate.Origin.Outside (turn V)
open Thermal.Exclusion
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross.Plane (State embed)
open Thermal.Exclusion.Detection.Positive.Disk (project0)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (atTime time_add time_zero recenter_time
  project_reverse read_after)
open Thermal.Exclusion.Detection.Positive.Opposite (reverse)
open Thermal.Exclusion.Detection.Mixing (borel borel_zero borel_wave)
open Thermal.Exclusion.Detection.Mixing.Purify (recenter read_eq)
open Thermal.Exclusion.Wall (vacuum)
open Axis.Purity (carry)
open Axis.Purity.Insert (sandwich)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {X Z F : Observable} (hX : IsBoundedObservable X) {p a b q r : ℕ}

def state (p : ℕ) (X : Observable) : State := by
  classical
  exact if h : IsBoundedObservable X then
    ⟨borel p X,by
      rw [mem_lpMeas_iff_aestronglyMeasurable]
      exact ⟨_,stronglyMeasurable_condExp,borel_zero h p⟩⟩
  else 0

theorem state_eq (p : ℕ) (X : Observable) : embed (state p X) = borel p X := by
  by_cases h : IsBoundedObservable X
  · rw [state,dite_eq_left h]
    rfl
  rw [state,dite_eq_right h,Mixing.borel,dite_eq_right h,map_zero]

theorem project0_borel (Y : Wall.Observable) : embed (project0 Y) = borel 0 Y := by
  rw [borel_wave,← read_eq,Mixing.Purify.read,recenter_time,Nat.cast_zero,neg_zero,time_zero]

theorem lower_pair (hZ : IsBoundedObservable Z) (hF : IsBoundedObservable F)
    (hd : DependsOn X (lower 2 (p:ℤ))) (hz : DependsOn Z (lower 2 (q:ℤ)))
    (he : F = Z ∘ reindex (turn (p+b)))
    (hf : DependsOn F {u : Site | |u 0| ≤ (r:ℤ)}) (ha : r ≤ a) (hb : r ≤ b)
    (hq : q = p+b+a) {Y : Wall.Observable} (hy : DependsOn Y (upper 2 0)) :
    (∫ σ, X σ * atTime q Y σ * Z σ ∂vacuum) =
      ⟪embed (project0 Y),carry hν (sandwich hν hF a b (V ν p X hX))⟫_ℝ ∧
    ∀ w : Whole ν, ⟪carry hν w,carry hν (sandwich hν hF a b (V ν p X hX))⟫_ℝ =
      (⟪w,sandwich hν hF a b (V ν p X hX)⟫_ℂ).re := by
  rw [← before hν hX hZ hF hd he hf ha hb hq,carry_eq]
  refine ⟨?_,real_pair hν (hX.mul hZ) q⟩
  rw [real_inner_comm,← Forecast.join_plane (X := X*Z) (hX.mul hZ) (fun _ _ h => congrArg₂ (· * ·)
    (hd fun z hz => h z (by
      change z 2 ≤ (q:ℤ)
      change z 2 ≤ (p:ℤ) at hz
      omega)) (hz h)) hy]
  exact integral_congr_ae (.of_forall fun _ => mul_right_comm ..)

include hX in
theorem upper_pair (Z : Wall.Observable) (hF : IsBoundedObservable F)
    (hd : DependsOn X (lower 2 (p:ℤ))) (he : F = ⇑Z ∘ reindex (turn (p+b)))
    (hf : DependsOn F {u : Site | |u 0| ≤ (r:ℤ)}) (ha : r ≤ a) (hb : r ≤ b)
    {Y : Wall.Observable} (hy : DependsOn Y (upper 2 0))
    (hz : DependsOn (recenter p Z) (upper 2 1)) {B : State →L[ℝ] State}
    (hB : project0 (Y * recenter p Z) = B (project0 (recenter p Z))) :
    (∫ σ, X σ * atTime p Y σ * Z σ ∂vacuum) =
      ⟪embed (B.adjoint (state p X)),carry hν ((sandwich hν hF a b).adjoint (V ν 0 1 one_bounded))⟫_ℝ ∧
    ∀ w : Whole ν, ⟪carry hν w,carry hν ((sandwich hν hF a b).adjoint (V ν 0 1 one_bounded))⟫_ℝ =
      (⟪w,(sandwich hν hF a b).adjoint (V ν 0 1 one_bounded)⟫_ℂ).re := by
  rw [← after hν Z hF he hf ha hb,carry_eq]
  refine ⟨?_,real_pair hν _ 0⟩
  have h₁ : DependsOn (Y * recenter p Z) (upper 2 0) := by
    intro σ τ hs
    exact congrArg₂ (· * ·) (hy hs) (hz fun z hz' => hs z (by
      change (0:ℤ) ≤ z 2
      exact le_trans zero_le_one hz'))
  have h₂ : atTime p (recenter p Z) = Z := by rw [recenter_time,time_add,add_neg_cancel,time_zero]
  rw [← project0_borel,project_reverse,embed.inner_map_map,ContinuousLinearMap.adjoint_inner_left,
    ← hB,← embed.inner_map_map,state_eq,← Forecast.join_plane hX hd h₁]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change X σ * atTime p Y σ * Z σ = X σ * (atTime p Y σ * atTime p (recenter p Z) σ)
  rw [h₂,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen
end
