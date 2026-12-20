module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EscapeBox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EscapeLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentFourth

/-! The fourth-charge bound gives positive probability of two distinct
infinite orbits in the ordered branch. It does not require this event to
have probability one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {β : ℝ} {Λ : Finset Site}

theorem networkVolume_fourth_le_escape (hβ : 0 ≤ β) (x : ↥Λ) :
    (moment (plusLaw β Λ) (siteCharge x.val ^ 4)).re ≤
      (networkVolume hβ Λ).toMeasure.real {ω | FourEscapes ω Λ x.val} := by
  let T := Λ.erase x.val
  have hT : T ⊆ Λ := Finset.erase_subset _ _
  have hx : x.val ∉ T := Finset.notMem_erase _ _
  have hall (z : ↥Λ) (hz : z ≠ x) : z.val ∈ T :=
    Finset.mem_erase.mpr ⟨fun he => hz (Subtype.ext he),z.property⟩
  rw [networkVolume_fourEscapes hβ x hT hall]
  exact Segment.four_le_escape hβ hT x hx hall

theorem networkLaw_fourth_le_multiple (hβ : 0 ≤ β) (x : Site) :
    (moment (plusState β) (siteCharge x ^ 4)).re ≤
      (networkLaw hβ).toMeasure.real {ω | MultipleInfinite ω} := by
  apply fourth_le_multiple_of_volume hβ x
  filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with Λ h
  exact networkVolume_fourth_le_escape hβ (⟨x,h (Finset.mem_singleton_self _)⟩ : ↥Λ)

theorem networkLaw_multiple_lower (hβ : 0 ≤ β) :
    spontaneousMagnetization 2 β ^ 16 ≤ (networkLaw hβ).toMeasure.real {ω | MultipleInfinite ω} :=
  (plus_site_power hβ 0 4).trans (networkLaw_fourth_le_multiple hβ 0)

theorem networkLaw_multiple_pos (hβ : 0 ≤ β) (hm : 0 < spontaneousMagnetization 2 β) :
    0 < (networkLaw hβ).toMeasure.real {ω | MultipleInfinite ω} :=
  (pow_pos hm 16).trans_le (networkLaw_multiple_lower hβ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
