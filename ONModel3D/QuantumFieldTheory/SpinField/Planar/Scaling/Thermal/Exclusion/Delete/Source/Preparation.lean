module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Prediction

/-! Derive the scalar cut bounds directly from local free predictions
of the original sources. The prediction radii and the center of the
far source can change on every lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Critical.Cut (crossing mem_crossing)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Visible.Cut (boundary)
open Wall (vacuum)
open scoped Topology
open Single (depth)
open Wall (nearScale farScale Geometry)

variable {B K n : ℕ} {p : Wall.Pair} {d M : ℝ}
open Stress.Fixed (prediction)

/-- The finite preparation data, measured before any wall projections
or changes of temperature. -/
structure Prepared (p : Wall.Pair) (B K n : ℕ) (d M : ℝ) : Prop where
  inside : ∃ t : ℕ, 2 ≤ t ∧ 4 * t ≤ depth B K n true ∧
    DependsOn p.X (box t : Set Site) ∧ nearScale B K d * prediction p.X t ≤ M
  outside : ∃ (r : ℕ) (x : Site) (Z : Wall.Observable),
    1 ≤ r ∧ 40 * (r : ℝ) ≤ ‖x‖ ∧ 40 * (↑(4 * B * n : ℕ) : ℝ) ≤ ‖x‖ ∧
    DependsOn Z (box r : Set Site) ∧ (∀ σ, p.Y σ = Z (shift x σ)) ∧
    farScale B d * prediction Z r ≤ M

theorem Prepared.large (h : Prepared p B K n d M) : 4 ≤ depth B K n true := by
  obtain ⟨_,ht,hr,_⟩ := h.inside
  omega

theorem Prepared.nonneg (h : Prepared p B K n d M) : 0 ≤ M := by
  obtain ⟨t,ht,_,_,hm⟩ := h.inside
  rw [prediction_eq (by omega : 0 < t) p.near_nonneg] at hm
  exact (mul_nonneg (by unfold nearScale Ring.inner; positivity)
    (integral_nonneg p.near_nonneg)).trans hm

theorem scalar (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {B K n : ℕ} {p : Wall.Pair} {d M : ℝ},
      Geometry p B K n → Prepared p B K n d M → Bound p B K n d (C * M) := by
  obtain ⟨I,hi,hin⟩ := free_le_prediction ht
  obtain ⟨O,ho,hout⟩ := distant ht
  refine ⟨max I O,lt_max_of_lt_left hi,?_⟩
  intro B K n p d M hg hp
  obtain ⟨t,ht',hg',hX,hcost⟩ := hp.inside
  obtain ⟨r,x,Z,hr,hxr,hx,hZ,he,hcost'⟩ := hp.outside
  refine ⟨hX.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))),?_,?_,?_⟩
  · rw [funext he]
    exact translated_far hxr hx hZ
  · have hu := hin ht' hg' p.X p.near_nonneg hX
    have ha : 0 ≤ nearScale B K d := by unfold nearScale Ring.inner; positivity
    refine (mul_le_mul_of_nonneg_left hu ha).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hcost hi.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.nonneg)
  · have hu := hout ((by decide : 1 ≤ 10).trans (Cover.size hg)) hr hxr hx hZ
    have ha : 0 ≤ farScale B d := by unfold farScale; positivity
    simp_rw [he]
    refine (mul_le_mul_of_nonneg_left hu ha).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hcost' ho.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.nonneg)

theorem of_prepared (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {B K n : ℕ} {p : Wall.Pair} {d M : ℝ},
      Geometry p B K n → Prepared p B K n d M → Cover p B K n d (C * M) := by
  obtain ⟨A,hA,h⟩ := cover ht
  obtain ⟨D,hD,h'⟩ := scalar ht
  refine ⟨A * D,mul_pos hA hD,?_⟩
  intro B K n p d M hg hp
  rw [mul_assoc]
  exact h hg hp.large (h' hg hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
end
