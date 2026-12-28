module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Exterior
import Mathlib.Tactic.Linarith

/-! Product lower bound and uniform separated upper bound at every
finite star strength, after taking the free thermodynamic limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Lattice.Certificate (score continuous_weight)
open Lattice.Certificate renaming weight → starWeight

open Lattice.Certificate (mean joint continuous_phase)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
open Stress.Fixed.Construction.WallGate (ExteriorPin)
open Filter
open scoped Topology

variable {C β t : ℝ}

private theorem free_limit (hβ : 0 ≤ β) {F : SpinConfiguration 2 → ℝ} (hc : Continuous F) :
    Tendsto (fun Λ => ∫ σ, F σ ∂(XY.freeLaw β Λ).toMeasure)
      atTop (𝓝 (∫ σ, F σ ∂(XY.freeState β).toMeasure)) :=
  ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨F, hc⟩ : C(SpinConfiguration 2, ℝ))).tendsto _).comp
      (XY.tendsto_freeLaw hβ (Ω := id) (fun S => eventually_ge_atTop S))

private theorem mean_limit (hβ : 0 ≤ β) (A : Finset Site) (a : Site) (t : ℝ) :
    Tendsto (fun Λ => mean (XY.freeLaw β Λ) A a t) atTop (𝓝 (mean (XY.freeState β) A a t)) :=
  free_limit hβ ((continuous_weight A a t).comp continuous_phase)

private theorem joint_limit (hβ : 0 ≤ β) (A B : Finset Site) (a b : Site) (t : ℝ) :
    Tendsto (fun Λ => joint (XY.freeLaw β Λ) A B a b t)
      atTop (𝓝 (joint (XY.freeState β) A B a b t)) :=
  free_limit hβ (((continuous_weight A a t).comp continuous_phase).fun_mul
    ((continuous_weight B b t).comp continuous_phase))

theorem product_le (hβ : 0 ≤ β) (A B : Finset Site) {a b : Site}
    (ha : a ∈ A) (hb : b ∈ B) (_hd : Disjoint A B) (ht : 0 ≤ t) :
    mean (XY.freeState β) A a t * mean (XY.freeState β) B b t ≤
      joint (XY.freeState β) A B a b t := by
  refine le_of_tendsto_of_tendsto ((mean_limit hβ A a t).mul (mean_limit hβ B b t))
    (joint_limit hβ A B a b t) ?_
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop B] with Λ hA hB
  rw [finite_mean hβ hA ha, finite_mean hβ hB hb, finite_joint hβ hA hB ha hb]
  exact positive_pair _ (fun _ => hβ) _ _ _ _ ht

theorem joint_le (hp : ExteriorPin C) (hβ : 0 ≤ β) (hu : β ≤ betaChi) (ht : 0 ≤ t)
    {R : ℕ} (hR : 1 ≤ R) (c : Site) (A B : Finset Site) {a b : Site}
    (ha : a ∈ A) (hb : b ∈ B)
    (hA : ∀ x ∈ A, ‖x - c‖ ≤ 2 * (R : ℝ)) (hB : ∀ x ∈ B, 10 * (R : ℝ) ≤ ‖x - c‖) :
    joint (XY.freeState β) A B a b t ≤
      C * (mean (XY.freeState β) A a t * mean (XY.freeState β) B b t) := by
  refine le_of_tendsto_of_tendsto (joint_limit hβ A B a b t)
    (((mean_limit hβ A a t).mul (mean_limit hβ B b t)).const_mul C) ?_
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop B] with Λ ha' hb'
  rw [finite_mean hβ ha' ha, finite_mean hβ hb' hb, finite_joint hβ ha' hb' ha hb]
  have hi (x : ↥Λ) (hx : x ∈ observedSites Λ A) :=
    hA x.val ((mem_observedSites _ _ _).mp hx)
  have ho (x : ↥Λ) (hx : x ∈ observedSites Λ B) :=
    hB x.val ((mem_observedSites _ _ _).mp hx)
  have hd : Disjoint (observedSites Λ A) (observedSites Λ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith only [h1, hi x hx, ho x hy]
  exact pair_le _ (fun _ => hβ) hd ((mem_observedSites _ _ _).mpr ha)
    ((mem_observedSites _ _ _).mpr hb) t ht (hp R hR c Λ _ _ hi ho β hβ hu 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star
