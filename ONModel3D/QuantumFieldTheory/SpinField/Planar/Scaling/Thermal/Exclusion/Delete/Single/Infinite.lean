module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Pin

/-! Exhaustion with the annulus and the two cuts fixed. No limit
interchange is needed between the temperature and the exterior volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open XY.Current (internalBonds mem_internal)
open Thermal.Ring (inner radius)
open Thermal.Ring.Lattice (band coupling state)
open Wall (Geometry)

open Stress.Fixed.Construction.WallGate.Door (tilt mass tilt_pos continuous_tilt)
open Stress.Fixed.Construction.Visible.Cut (boundary)
open NonGaussian (betaChi)
open Current (standardCurvature)
open Ring.Endpoint (spin angles)
open Ring.Lattice (graph)
open scoped Topology

variable {B K n : ℕ} {p : Wall.Pair} {C b : ℝ} {F : SpinConfiguration 2 → ℝ}

theorem tendsto_mean (K R : ℕ) (hb : 0 ≤ b) (hf : Continuous F) :
    Tendsto (fun Λ => mean Λ (coupling K R b) F) atTop
      (𝓝 (∫ σ, F σ ∂(state K R b).toMeasure)) := by
  refine (Ring.Lattice.tendsto_average K R hb hf).congr' (.of_forall fun Λ => ?_)
  change (∫ a, F (spin Λ a) ∂(angles (graph Λ K R hb)).toMeasure) =
    mean Λ (coupling K R b) F
  rw [mean, field, LayerBridge.Twist.graphWeight_eq]
  exact FixedCenter.Four.Word.integral_law (graph Λ K R hb).charge
    (graph Λ K R hb).coupling (fun z => F (spin Λ z))

theorem ordinary_limit (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) (e : Bool)
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hd : DependsOn F (annulus B K n : Set Site)) :
    let P := state K (radius B K n) b
    let D := bonds B K n e
    (∫ σ, F σ ∂P.toMeasure) * mass P D ≤
      price C * ∫ σ, F σ * tilt D σ ∂P.toMeasure := by
  intro P D
  let R := radius B K n
  let J := coupling K R b
  refine le_of_tendsto_of_tendsto ((tendsto_mean K R hb hf).mul
    (tendsto_mean K R hb (continuous_tilt D)))
    ((tendsto_mean K R hb (hf.fun_mul (continuous_tilt D))).const_mul _) ?_
  filter_upwards [eventually_ge_atTop (annulus B K n),
    eventually_ge_atTop (boundary (depth B K n e))] with Λ ha ht
  have hu : D ⊆ internalBonds Λ := (bonds_ends hg hr e).trans (XY.Current.internal_mono ht)
  rw [mean_erase hu (on_cut hg hr b e), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ordinary hg hr hc hb hb' ha e hf hp hd)
    (mean_nonneg Λ J (fun _ => (tilt_pos _ _).le))

theorem missing_limit (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) (e : Bool)
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hd : DependsOn F (remaining p e)) (j : Bool × Bool) :
    let P := state K (radius B K n) b
    let D := bonds B K n e
    let G (σ : SpinConfiguration 2) := prediction (coupling K (radius B K n) b) B K n j σ * F σ
    (∫ σ, G σ * tilt D σ ∂P.toMeasure) ≤
      price C ^ 2 * (∫ σ, G σ ∂P.toMeasure) * mass P D := by
  intro P D G
  let R := radius B K n
  let J := coupling K R b
  have hG : Continuous G := (continuous_prediction (coupling_nonneg _ _ hb) hg j).mul hf
  refine le_of_tendsto_of_tendsto (tendsto_mean K R hb (hG.fun_mul (continuous_tilt D)))
    (((tendsto_mean K R hb hG).const_mul _).mul (tendsto_mean K R hb (continuous_tilt D))) ?_
  filter_upwards [eventually_ge_atTop (annulus B K n),
    eventually_ge_atTop (boundary (depth B K n e))] with Λ ha ht
  have hu : D ⊆ internalBonds Λ := (bonds_ends hg hr e).trans (XY.Current.internal_mono ht)
  rw [mean_erase hu (on_cut hg hr b e)]
  exact mul_le_mul_of_nonneg_right (missing hg hr hc hb hb' ha e hf hp hd j)
    (mean_nonneg Λ J (fun _ => (tilt_pos _ _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
