module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Weight
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-! On the mesh of a row with a large correlation length every magnetic
cylinder in a fixed shell is a continuous function of finitely many
weighted spin sums in a cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Length (Band)
open Reheat (Growth)
open QFTInfra.Foundation
open Infrared.Moving (Cylinder)
open Fold (scale)
open Displacement.Approximation (Values)

variable {S : LatticeFamily} {η c C : ℝ} {D : Set (Point 2)}

theorem weight_le {z B s : ℝ} {r : ℕ} (hz : 0 ≤ z) (h : z * ((r:ℝ)⁻¹)^3 ≤ B / s)
    (f : SpinTest 2) (k : Fin 2) (x : Site) :
    |weight z r f k x| ≤ B * SchwartzMap.seminorm ℝ 0 0 f / s := by
  have hf := (PiLp.norm_apply_le (f (fun i => (r:ℝ)⁻¹ * (x i : ℝ))) k).trans
    (SchwartzMap.norm_le_seminorm ℝ f _)
  rw [weight,abs_mul,abs_of_nonneg (by positivity),mul_div_right_comm]
  exact mul_le_mul h hf (abs_nonneg _) ((by positivity : 0 ≤ z * ((r:ℝ)⁻¹)^3).trans h)

theorem cylinder (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hD : D ⊆ {x | ‖x‖ < 10}) (Y : Cylinder D) :
    ∃ (m : ℕ) (f : Values m → ℝ) (k : Fin m → Fin 2) (B : ℝ),
      Continuous f ∧ (∀ y, |f y| ≤ 1) ∧ 0 ≤ B ∧
      ∀ᶠ r : ℕ in atTop, ∀ (hr : 0 < r) (b : Band), (24*r : ℕ) * Thermal.m b ≤ 1 →
        ∃ w : Fin m → Site → ℝ,
          (∀ j x, |w j x| ≤ B / scale (XY.freeState b) (3*(4*r))) ∧
          ∀ σ, Y.value ((unit b r).val • S (spacing r hr) σ) = f (values (4*r) w k σ) := by
  obtain ⟨B,hB,hb⟩ := unit_bound hg hη hc
  let e : Fin Y.count × Fin 2 ≃ Fin (Y.count*2) := finProdFinEquiv
  let G := ∑ i, SchwartzMap.seminorm ℝ 0 0 (Y.test i)
  have hG (i : Fin Y.count) : SchwartzMap.seminorm ℝ 0 0 (Y.test i) ≤ G :=
    Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℝ 0 0 (Y.test i))
      (fun _ _ => apply_nonneg _ _) (Finset.mem_univ i)
  have hG₀ : 0 ≤ G := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  refine ⟨Y.count*2,fun y => Y.read fun i => ∑ k, y (e (i,k)),fun j => (e.symm j).2,B*G,
    by fun_prop,fun _ => Y.bound _,by positivity,?_⟩
  filter_upwards [hb] with r hb hr b hm
  refine ⟨fun j => weight (unit b r).val r (Y.test (e.symm j).1) (e.symm j).2,
    fun j x => ?_,fun σ => ?_⟩
  · refine (weight_le (unit b r).property.le (hb b hm) _ _ _).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hG _) hB.le)
      (Real.sqrt_nonneg _)
  · unfold Cylinder.value
    congr 1
    funext i
    rw [field_eq hS (Y.inside i) hD hr]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [values,Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation
end
