module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Cloud
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Split a cloud into its two parts and isolate the radial interval beyond a given scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

namespace Cloud

variable (c u : Cloud)

theorem covered (t : ℝ) :
    cover (c.add u).point (c.add u).height t =
      cover c.point c.height t ∪ cover u.point u.height t := by
  ext y
  constructor
  · intro h
    obtain ⟨i,hi,hh⟩ := mem_iUnion.mp h
    cases i with
    | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,hi,hh⟩)
    | inr i => exact Or.inr (mem_iUnion.mpr ⟨i,hi,hh⟩)
  rintro (h|h) <;> obtain ⟨i,hi,hh⟩ := mem_iUnion.mp h
  · exact mem_iUnion.mpr ⟨.inl i,hi,hh⟩
  exact mem_iUnion.mpr ⟨.inr i,hi,hh⟩

theorem subadd (D : ℝ) : (c.add u).cost D ≤ c.cost D + u.cost D := by
  have h := Atlas.Gap.integrable c.pos c.point D
  have k := Atlas.Gap.integrable u.pos u.point D
  unfold cost total
  rw [← integral_add h k]
  refine integral_mono (Atlas.Gap.integrable (c.add u).pos _ _) (h.add k) ?_
  intro t
  change _ ≤ density c.point c.height t + density u.point u.height t
  unfold density mass
  rw [← add_div,covered]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) (by positivity)

def high (s D : ℝ) := ∫ t in Ioc s D, density c.point c.height t

theorem integrable (h : 0 ≤ s) (D : ℝ) : IntegrableOn (density c.point c.height) (Ioc s D) :=
  (Atlas.Gap.integrable c.pos c.point D).mono_set (Ioc_subset_Ioc_left h)

theorem split (hs : 0 ≤ s) (hd : s ≤ D) : c.cost D = c.cost s + c.high s D := by
  unfold cost total high
  rw [← Ioc_union_Ioc_eq_Ioc hs hd,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (Atlas.Gap.integrable c.pos c.point s) (c.integrable hs D)]

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
