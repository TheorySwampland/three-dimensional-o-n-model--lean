module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Inset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Common
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-! The local collars and all finite grid windows have one common
regular parameter, available in every nonempty open interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical MeasureTheory Set Metric
open Recovery.Plane.Contact (exceptional countable_exceptional)
open Recovery.Plane.Footprint.Exterior.Grid (Cell)

abbrev Domain := Fin 5 ⊕ (ℕ × ℕ × Finset Cell × Fin 3)

variable {K E : Set ℂ} (g : Collar K E)

def Collar.region : Domain → ℝ → Set ℂ
  | .inl i => ![g.D,g.C,fun t => g.C t \ g.A t,fun t => g.D t \ g.A t,fun t => g.D t \ g.B t] i
  | .inr (m,n,s,i) =>
    ![fun t => panels (side m) (padding n t) s,
      fun t => panels (side m) (padding n t) s \ tiles (side m) (width n t) s,
      fun t => g.D t \ tiles (side m) (width n t) s] i

theorem Collar.region_mono (i : Domain) : Monotone (g.region i) := by
  rcases i with i|⟨m,n,s,i⟩
  · fin_cases i
    · exact g.D_mono
    · exact g.C_mono
    · exact fun _ _ h => sdiff_subset_sdiff (g.C_mono h) (g.A_anti h)
    · exact fun _ _ h => sdiff_subset_sdiff (g.D_mono h) (g.A_anti h)
    · exact fun _ _ h => sdiff_subset_sdiff (g.D_mono h) (g.B_anti h)
  · fin_cases i
    · exact panel_mono m n s
    · exact fun _ _ h => sdiff_subset_sdiff (panel_mono m n s h) (tile_anti m n s h)
    · exact fun _ _ h => sdiff_subset_sdiff (g.D_mono h) (tile_anti m n s h)

theorem Collar.region_open (i : Domain) (t : ℝ) : IsOpen (g.region i t) := by
  rcases i with i|⟨m,n,s,i⟩
  · fin_cases i
    · exact g.D_open t
    · exact g.C_open t
    · exact (g.C_open t).sdiff (g.A_closed t)
    · exact (g.D_open t).sdiff (g.A_closed t)
    · exact (g.D_open t).sdiff (g.B_closed t)
  · fin_cases i
    · exact panels_open _ _ _
    · exact (panels_open _ _ _).sdiff (tiles_closed _ _ _)
    · exact (g.D_open t).sdiff (tiles_closed _ _ _)

theorem Collar.region_buffer (i : Domain) {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
    ∃ e > 0, thickening e (g.region i t) ⊆ g.region i u := by
  obtain ⟨e,he,hC,hD,hA,hB⟩ := g.buffer ht htu
  rcases i with i|⟨m,n,s,i⟩
  · refine ⟨e,he,?_⟩
    fin_cases i
    · exact hD
    · exact hC
    · exact thickening_sdiff_subset hC hA
    · exact thickening_sdiff_subset hD hA
    · exact thickening_sdiff_subset hD hB
  let er := width n u-width n t
  let el := (padding n t-padding n u)/2
  let δ := min e (min er el)
  have ht' : width n t < width n u := width_lt n ht htu
  have hp' : padding n u < padding n t := padding_lt n ht htu
  have hδ : 0 < δ := lt_min he (lt_min (sub_pos.mpr ht') (half_pos (sub_pos.mpr hp')))
  have hr : δ ≤ er := (min_le_right _ _).trans (min_le_left _ _)
  have hl : δ ≤ el := (min_le_right _ _).trans (min_le_right _ _)
  have hD' := (thickening_mono (min_le_left e (min er el)) (g.D t)).trans hD
  have htile := thickening_tiles (l := side m) hr s
  have hpanel := thickening_panels (l := side m) hp' hl s
  refine ⟨δ,hδ,?_⟩
  fin_cases i
  · exact hpanel
  · exact thickening_sdiff_subset hpanel htile
  · exact thickening_sdiff_subset hD' htile

theorem Collar.exists_regular (μ : FieldLaw 2) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ i : Domain, t ∉ exceptional μ (g.region i) :=
  Recovery.Plane.Contact.exists_regular_parameter μ g.region g.region_mono hab

theorem Collar.exists_regular_avoiding (μ : FieldLaw 2) {bad : Set ℝ} (hbad : bad.Countable)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ bad ∧ ∀ i : Domain, t ∉ exceptional μ (g.region i) := by
  let bad' := bad ∪ ⋃ i : Domain, exceptional μ (g.region i)
  have hc : bad'.Countable :=
    hbad.union (countable_iUnion fun i => countable_exceptional μ (g.region_mono i))
  by_contra h
  have hsub : Ioo a b ⊆ bad' := by
    intro t ht
    by_contra hf
    exact h ⟨t,ht,fun hz => hf (Or.inl hz),fun i hz =>
      hf (Or.inr (mem_iUnion.mpr ⟨i,hz⟩))⟩
  have hz := (hc.mono hsub).measure_zero volume
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

theorem Collar.exists_after_avoiding (μ : FieldLaw 2) {L : Set ℝ} (hL : L.Countable)
    {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
    ∃ v ∈ Ioo t u, v ∈ Ioo (0:ℝ) 1 ∧ v ∉ g.aligned L ∧
      ∀ i : Domain, v ∉ exceptional μ (g.region i) := by
  obtain ⟨v,hv,ha,h⟩ := g.exists_regular_avoiding μ (g.aligned_countable hL) (lt_min htu ht.2)
  exact ⟨v,⟨hv.1,hv.2.trans_le (min_le_left _ _)⟩,
    ⟨ht.1.trans hv.1,hv.2.trans_le (min_le_right _ _)⟩,ha,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
