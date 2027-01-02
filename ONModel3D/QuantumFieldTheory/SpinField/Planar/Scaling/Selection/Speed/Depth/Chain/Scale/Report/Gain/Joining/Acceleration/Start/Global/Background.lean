module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compute only the additional covered volume after retaining a fixed family of exterior centers. Every estimate for adding new centers to the original support also applies in this presence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology

namespace Background

open Spherical.Atlas
open Network.Volume (unitVolume)
open Set
variable {ι α β χ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype χ]
    {p : ι → Atlas.Space} {a : ι → ℝ}
    {q : α → Atlas.Space} {b : α → ℝ}
    {x : β → Atlas.Space} {c : β → ℝ}
    {v : χ → Atlas.Space} {d : χ → ℝ}
    {D s r : ℝ}

omit [Fintype ι] [Fintype α] in
theorem cover_sum (p : ι → Atlas.Space) (a : ι → ℝ)
    (q : α → Atlas.Space) (b : α → ℝ) (r : ℝ) :
    Gap.cover (Sum.elim p q) (Sum.elim a b) r = Gap.cover p a r ∪ Gap.cover q b r := by
  ext y
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    cases i with
    | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    | inr i => exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
  rintro (h | h) <;> obtain ⟨i,hi⟩ := mem_iUnion.mp h
  · exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
  exact mem_iUnion.mpr ⟨Sum.inr i,hi⟩

theorem area_increment {A B C E : Set Atlas.Space} (hA : MeasurableSet A) (hB : E ⊆ A ∪ B) :
    area.real (E ∪ C) - area.real (A ∪ C) ≤ area.real (A ∪ B) - area.real A := by
  have hh : E ∪ C ⊆ (A ∪ C) ∪ ((A ∪ B) \ A) := by
    intro z hz
    rcases hz with hz|hz
    · by_cases ha : z ∈ A
      · exact Or.inl (Or.inl ha)
      exact Or.inr ⟨hB hz,ha⟩
    exact Or.inl (Or.inr hz)
  have h := (measureReal_mono (μ := area) hh).trans (measureReal_union_le ..)
  rw [measureReal_sdiff subset_union_left hA] at h
  linarith only [h]

def extra (p : ι → Atlas.Space) (a : ι → ℝ) (q : α → Atlas.Space) (b : α → ℝ)
    (D : ℝ) :=
  Gap.total (Sum.elim p q) (Sum.elim a b) D - Gap.total q b D

omit [Fintype ι] [Fintype α] in
theorem positive (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∀ j, 0 < Sum.elim a b j :=
  Sum.rec ha hb

theorem extra_nonneg (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (D : ℝ) :
    0 ≤ extra p a q b D :=
  sub_nonneg.mpr (Gap.dominate (p := q) (q := Sum.elim p q) hb (positive ha hb)
    (fun i => ⟨Sum.inr i,rfl,le_rfl⟩) D)

theorem extra_le (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (D : ℝ) :
    extra p a q b D ≤ Gap.total p a D := by
  unfold extra Gap.total
  rw [sub_le_iff_le_add,← integral_add (Gap.integrable ha p D) (Gap.integrable hb q D)]
  refine integral_mono (Gap.integrable (positive ha hb) _ D)
    ((Gap.integrable ha p D).add (Gap.integrable hb q D)) fun r => ?_
  simp only [Gap.density,Gap.mass,cover_sum,← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le ..) (by positivity)

theorem increment (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (h : ∀ r, Gap.cover v d r ⊆ Gap.cover p a r ∪ Gap.cover x c r) (D : ℝ) :
    extra v d q b D - extra p a q b D ≤
      Gap.total (Sum.elim p x) (Sum.elim a c) D - Gap.total p a D := by
  unfold extra Gap.total
  rw [sub_sub_sub_cancel_right,← integral_sub (Gap.integrable (positive hd hb) _ D)
    (Gap.integrable (positive ha hb) _ D),← integral_sub (Gap.integrable (positive ha hc) _ D)
    (Gap.integrable ha _ D)]
  refine integral_mono ((Gap.integrable (positive hd hb) _ D).sub
    (Gap.integrable (positive ha hb) _ D)) ((Gap.integrable (positive ha hc) _ D).sub
    (Gap.integrable ha _ D)) fun r => ?_
  simp only [Gap.density,Gap.mass,cover_sum,← sub_div]
  exact div_le_div_of_nonneg_right
    (area_increment (Gap.cover_measurable p a r) (h r)) (by positivity)

end Background

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
