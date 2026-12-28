module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Definition
import Mathlib.Tactic.Ring

/-! # Projection of replicas to their original one-point magnetic tags -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {μ : Channel.State} {X : ℝ} {D : Finset White.Tag} {A L : Finset Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ} {n : ℕ}

theorem tag_mem (e : Copies X D n) (u : ↥D × Fin n) : e.tag u ∈ e.labels :=
  mem_map.mpr ⟨u,mem_univ _,rfl⟩

def project (c : Copies X D 1) (e : Copies X D n) (j : Tag) : Tag :=
  if hj : j ∈ e.labels then b c (mem_map.mp hj).choose.1 else j

def weight (e : Copies X D n) (j : Tag) : ℝ :=
  if j ∈ e.labels then (Real.sqrt n)⁻¹ else 1

theorem project_tag (c : Copies X D 1) (e : Copies X D n) (d : ↥D) (i : Fin n) :
    project c e (e.tag (d,i)) = b c d := by
  have hj := tag_mem e (d,i)
  rw [project,dite_eq_left hj,e.tag.injective (mem_map.mp hj).choose_spec.2]

theorem weight_tag (e : Copies X D n) (d : ↥D) (i : Fin n) :
    weight e (e.tag (d,i)) = (Real.sqrt n)⁻¹ :=
  ite_eq_left (tag_mem e _)

theorem weight_nonneg (e : Copies X D n) (j : Tag) : 0 ≤ weight e j := by
  unfold weight
  split
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  exact zero_le_one

theorem project_old (c : Copies X D 1) {e : Copies X D n} (he : Disjoint A e.labels)
    {j : Tag} (hj : j ∈ A) : project c e j = j := dite_eq_right (disjoint_left.mp he hj)

theorem weight_old {e : Copies X D n} (he : Disjoint A e.labels)
    {j : Tag} (hj : j ∈ A) : weight e j = 1 := ite_eq_right (disjoint_left.mp he hj)

theorem project_mem (c : Copies X D 1) {e : Copies X D n}
    (he : Disjoint A e.labels) {j : Tag} (hj : j ∈ A ∪ e.labels) :
    project c e j ∈ A ∪ c.labels := by
  rcases mem_union.mp hj with ho|hc
  · rw [project_old c he ho]
    exact mem_union_left _ ho
  obtain ⟨⟨d,i⟩,_,rfl⟩ := mem_map.mp hc
  rw [project_tag]
  exact mem_union_right _ (b_mem c d)

theorem leg_project (c : Copies X D 1) (e : Copies X D n) (j : Tag) (k : Fin 2)
    (σ : Channel.Field) :
    Signs.leg j k σ = weight e j * Signs.leg (project c e j) k σ := by
  by_cases hj : j ∈ e.labels
  · obtain ⟨⟨d,i⟩,_,rfl⟩ := mem_map.mp hj
    rw [project_tag,weight_tag,← label_eq]
    simp only [Signs.leg,Relay.reading_apply,e.support,e.amplitude,label]
    ring
  rw [project,dite_eq_right hj,weight,ite_eq_right hj,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
