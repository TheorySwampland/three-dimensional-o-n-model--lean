module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Determine.Filter
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A fixed free tail can be realized on an ordinary sequence while
preserving any one prescribed event. This permits using the pointwise
lattice estimates, which were proved for sequential field limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter MeasureTheory
open FirstZero.Return (Tail)
open scoped Topology

variable {D : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2} {U : Tail}

theorem Family.realize (h : Family s F) {E : Set ℕ} (he : E ∈ U.val) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ (∀ᶠ i in atTop, a i ∈ E) ∧
      HasFieldLimit atTop (s.field ∘ a) (F U) := by
  let π := fun P : FieldLaw 2 => P.map OrderedPhase.fieldCoordinates
  have hc : Continuous π := ProbabilityMeasure.continuous_map
    (OrderedPhase.continuous_fieldCoordinates (N := 2))
  obtain ⟨L,hL,hU,hT,hs⟩ := FirstZero.Return.tail_filter (π ∘ s.field) U
  have hle : (U.val : Filter ℕ) ≤ L ⊓ 𝓟 E := le_inf hU (le_principal_iff.mpr he)
  have : (L ⊓ 𝓟 E).NeBot := neBot_of_le hle
  obtain ⟨a,ha⟩ := (L ⊓ 𝓟 E).exists_seq_tendsto
  obtain ⟨k,P,hk,hl⟩ := extract (s.b ∘ a) (s.u ∘ a)
  have ht := ha.comp hk.tendsto_atTop
  have hp := hs (a ∘ k) (π P) (ht.mono_right inf_le_left) ((hc.tendsto _).comp hl.1)
  have heq : P = F U := OrderedPhase.fieldLaw_ext_of_coordinates
    (congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique (hp.mono_left hU) ((hc.tendsto _).comp (h.limit U).1)))
  subst P
  exact ⟨a ∘ k,ht.mono_right (inf_le_left.trans hT),
    ht.eventually_mem (mem_inf_of_right (mem_principal_self E)),hl⟩

theorem Family.pass_on (h : Family s F) (U : Tail) {p : ℕ → Prop}
    (he : ∀ᶠ k in (U.val : Filter ℕ), p k) {Y : Type*} [TopologicalSpace Y]
    {f : ℕ → Y} {y : Y}
    (hx : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → (∀ᶠ i in atTop, p (a i)) →
      HasFieldLimit atTop (s.field ∘ a) (F U) →
      Tendsto (f ∘ a) atTop (𝓝 y)) :
    Tendsto f (U.val : Filter ℕ) (𝓝 y) := by
  refine tendsto_def.mpr fun V hV => ?_
  by_contra ht
  have hx' : (f ⁻¹' V)ᶜ ∈ U.val := Ultrafilter.compl_mem_iff_notMem.mpr ht
  obtain ⟨a,ha,hh,hl⟩ := h.realize (U := U) (E := {k | p k} ∩ (f ⁻¹' V)ᶜ) (inter_mem he hx')
  have hb : ∀ᶠ i in atTop, a i ∈ (f ⁻¹' V)ᶜ := hh.mono fun _ hi => hi.2
  obtain ⟨i,hi,hbad⟩ := (hb.and ((hx a ha (hh.mono fun _ hi => hi.1) hl).eventually_mem hV)).exists
  exact hi hbad

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
