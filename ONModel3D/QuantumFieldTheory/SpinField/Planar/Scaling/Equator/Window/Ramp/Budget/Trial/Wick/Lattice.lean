module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
public import ONModel3D.StatisticalMechanics.Specification

/-!
# The aligned wall as a field

A bond which leaves the region acts on its inner end as a field along the
aligned wall. The conditional law in a region with any true wall is an angular
weight on the bonds of the region. At the aligned wall it is the weight of the
inner graph with this field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick

open Finset MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.PhaseDiagram.XY
open NonGaussian (betaChi)
open Stress.Fixed.Construction.WallGate (first last index)

variable {T : Finset Site} {β : ℝ}

theorem re_inv (z : Circle) : re z⁻¹ = re z := by
  rw [re, Circle.coe_inv_eq_conj, Complex.conj_re]
  rfl

/-- The field of the aligned wall at one site. -/
def push (β : ℝ) (T : Finset Site) (k : Site) : ℝ :=
  ∑ e : ↥(incidentBonds T), if e.val.1 ∈ T ∧ target e.val ∈ T then 0 else
    β * ((if e.val.1 = k then 1 else 0) + if target e.val = k then 1 else 0)

theorem push_nonneg (hβ : 0 ≤ β) (T : Finset Site) (k : Site) : 0 ≤ push β T k := by
  refine sum_nonneg fun e _ => ?_
  split
  · exact le_rfl
  · refine mul_nonneg hβ (add_nonneg ?_ ?_) <;> split <;> norm_num

theorem bond_split (β : ℝ) (o : ↥T) (z : ↥T → Circle) (e : ↥(incidentBonds T)) :
    β * re (bondCharge T e z * 1) = freeCoupling β T T e * re (z (first o e) / z (last o e) * 1) +
      ∑ k : ↥T, (if e.val.1 ∈ T ∧ target e.val ∈ T then 0 else
        β * ((if e.val.1 = k.val then 1 else 0) + if target e.val = k.val then 1 else 0)) *
          re (z k * 1) := by
  have hb : bondCharge T e z = inside T e.val.1 z / inside T (target e.val) z := rfl
  have hin (x : Site) (hx : x ∈ T) : inside T x z = z ⟨x, hx⟩ := by
    rw [inside, dite_eq_left hx]
    rfl
  have hout (x : Site) (hx : x ∉ T) : inside T x z = 1 := by
    rw [inside, dite_eq_right hx]
    rfl
  have hs (x : Site) (hx : x ∈ T) : (∑ k : ↥T, (if x = k.val then (1 : ℝ) else 0) * re (z k)) =
      re (z ⟨x, hx⟩) := by
    rw [sum_eq_single_of_mem (⟨x, hx⟩ : ↥T) (mem_univ _) fun k _ hk => by
      rw [ite_eq_right fun h => hk (Subtype.ext h.symm), zero_mul], ite_eq_left rfl, one_mul]
  have hn (x : Site) (hx : x ∉ T) : (∑ k : ↥T, (if x = k.val then (1 : ℝ) else 0) * re (z k)) =
      0 := sum_eq_zero fun k _ => by
    have h : x ≠ k.val := fun h => hx (by rw [h]; exact k.property)
    rw [ite_eq_right h, zero_mul]
  simp only [mul_one]
  rw [hb]
  by_cases h₁ : e.val.1 ∈ T <;> by_cases h₂ : target e.val ∈ T
  · rw [hin _ h₁, hin _ h₂, freeCoupling, ite_eq_left ⟨h₁, h₂⟩, first, last, index, index,
      dite_eq_left h₁, dite_eq_left h₂]
    simp only [ite_eq_left (And.intro h₁ h₂), zero_mul, sum_const_zero, add_zero]
  · have h : ¬(e.val.1 ∈ T ∧ target e.val ∈ T) := fun h => h₂ h.2
    simp only [ite_eq_right h, mul_assoc, add_mul, ← mul_sum, sum_add_distrib, freeCoupling]
    rw [hs _ h₁, hn _ h₂, hin _ h₁, hout _ h₂, div_one, zero_mul, zero_add, add_zero]
  · have h : ¬(e.val.1 ∈ T ∧ target e.val ∈ T) := fun h => h₁ h.1
    simp only [ite_eq_right h, mul_assoc, add_mul, ← mul_sum, sum_add_distrib, freeCoupling]
    rw [hn _ h₁, hs _ h₂, hout _ h₁, hin _ h₂, one_div, re_inv, zero_mul, zero_add, zero_add]
  · exact absurd (mem_incident.mp e.property) (by tauto)

theorem wall_weight (β : ℝ) (o : ↥T) :
    angleWeight (bondCharge T) (fun _ => β) 1 = angleWeight (charges (first o) (last o))
      (Sum.elim (freeCoupling β T T) fun k : ↥T => push β T k.val) 1 := by
  funext z
  refine congrArg Real.exp ?_
  rw [Fintype.sum_sum_type]
  change (∑ e, β * re (bondCharge T e z * 1)) =
    (∑ e, freeCoupling β T T e * re (z (first o e) / z (last o e) * 1)) +
      ∑ k : ↥T, push β T k.val * re (z k * 1)
  simp only [push, sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => bond_split β o z e

theorem wall_average (β : ℝ) (o : ↥T) (G : (↥T → Circle) → ℝ) :
    angleAverage (bondCharge T) (fun _ => β) 1 G = angleAverage (charges (first o) (last o))
      (Sum.elim (freeCoupling β T T) fun k : ↥T => push β T k.val) 1 G := by
  rw [angleAverage, angleAverage, partition, partition, wall_weight β o]

/-- The conditional law at any true wall in the angles of the region. -/
theorem integral_wall (β : ℝ) (τ : SpinConfiguration 2) (F : C(SpinConfiguration 2, ℝ))
    {G : (↥T → Circle) → ℝ} (h : ∀ η, F (fillRegion T τ η) = G (points ↥T η)) :
    (∫ σ, F σ ∂(updateLaw β T τ).toMeasure) =
      angleAverage (bondCharge T) (fun _ => β) (bondPhase T τ) G := by
  let W := angleWeight (bondCharge T) (fun _ => β) (bondPhase T τ)
  have he (G : (↥T → Circle) → ℝ) :=
    (points_preserving ↥T).integral_comp (points ↥T).measurableEmbedding G
  rw [integral_updateLaw, angleAverage, partition, ← he W, ← he (fun y => G y * W y)]
  simp only [resample, finiteExpectation, h, weight_eq_angle, W]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick
end
