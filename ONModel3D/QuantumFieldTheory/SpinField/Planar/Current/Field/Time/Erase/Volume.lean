module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Definition

/-! Restrict the entrance measure to physical arrivals. Its
continuation tests are dominated by those of the physical bridge.
The remaining weighted time has exactly the same integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase

open Filter MeasureTheory NonGaussian StatisticalMechanics
open Scaling.Thermal.Length.Weak (ghost erase)
open Volume (Dominated)
open scoped ENNReal

variable {I E Ω : Type} [Fintype I] [Fintype E] [DecidableEq I] [MeasurableSpace Ω]
    {G : Bridge.Graph I E} {S : Finset I} {h : ℝ} {hh : 0 ≤ h}
    {Q : Option I → ℝ} {a : I} {μ : Measure Ω} {b : Ω → Option I} {p : Ω → Option I → ℝ}

omit [Fintype I] [DecidableEq I] in
private theorem physical_eq (Q : Option I → ℝ) : (erase * Q) ∘ some = Q ∘ some := by
  funext i
  simp [erase]

omit [Fintype I] [DecidableEq I] in
private theorem zero {q : Option I → ℝ} (hq : 0 ≤ q) (hu : q ≤ erase * Q) : q none = 0 :=
  (hu none).trans_eq (by simp [erase]) |>.antisymm (hq none)

variable (hd : Dominated (ghost G S hh) (erase * Q) (some a) μ b p)

include hd

theorem physical : MeasurableSet {ω | b ω ≠ none} :=
  (hd.vertex none).compl

theorem restriction (j : I) {F : (I → ℝ) → ℝ} (hf : Continuous F) :
    (∫⁻ ω, ENNReal.ofReal (Bridge.Chain.see (ghost G S hh) (p ω) (b ω) (some j)
      (fun r => F (r ∘ some))) ∂μ) =
    ∫⁻ ω, ENNReal.ofReal (Bridge.Chain.see G (p ω ∘ some) ((b ω).getD a) j F)
      ∂μ.restrict {ω | b ω ≠ none} := by
  have hm : Measurable (fun r : Option I → ℝ => F (r ∘ some)) :=
    hf.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (some i))
  rw [← lintegral_indicator (physical hd)]
  refine lintegral_congr_ae ?_
  filter_upwards [hd.inside] with ω hω
  have hr := zero hω.1 hω.2
  cases he : b ω with
  | none =>
    rw [Set.indicator_of_notMem (show ω ∉ {u | b u ≠ none} from not_not.mpr he),
      see_none G S hh hω.1 hr,ENNReal.ofReal_zero]
  | some i =>
    rw [Set.indicator_of_mem (show ω ∈ {u | b u ≠ none} from by simp [he]),
      reading G S hh hr i j hm]
    simp only [he,Option.getD_some]
    rfl

theorem dominated :
    Dominated G (Q ∘ some) a (μ.restrict {ω | b ω ≠ none})
      (fun ω => (b ω).getD a) (fun ω => p ω ∘ some) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    by_cases hi : a = i
    · have he : {ω | (b ω).getD a = i} = {ω | b ω = some i} ∪ {ω | b ω = none} := by
        ext ω
        cases hω : b ω <;> simp [hω,hi]
      rw [he]
      exact (hd.vertex _).union (hd.vertex _)
    have he : {ω | (b ω).getD a = i} = {ω | b ω = some i} := by
      ext ω
      cases hω : b ω <;> simp [hω,hi]
    rw [he]
    exact hd.vertex _
  · exact Measurable.of_eval fun i => (measurable_pi_apply (some i)).comp hd.radii
  · refine ae_restrict_of_ae ?_
    filter_upwards [hd.inside] with ω hω
    exact ⟨fun i => hω.1 (some i),fun i => (hω.2 (some i)).trans_eq
      (congrFun (physical_eq Q) i)⟩
  · intro j F hf hn
    have hc : Continuous (fun r : Option I → ℝ => F (r ∘ some)) :=
      hf.comp (continuous_pi fun i => continuous_apply (some i))
    have hu := hd.bound (some j) _ hc fun r hr hr' =>
      hn _ (fun i => hr (some i)) (fun i => (hr' (some i)).trans_eq (congrFun (physical_eq Q) i))
    rw [restriction hd j hf,reading G S hh (by simp [erase]) a j hc.measurable,
      physical_eq Q] at hu
    exact hu

theorem future (D : Finset Site) (P : Site → I) (d : Ω → Site → ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Volume.future (ghost G S hh) D (some ∘ P)
      (b ω) (p ω) (d ω)) ∂μ) =
    ∫⁻ ω, ENNReal.ofReal (Volume.future G D P ((b ω).getD a) (p ω ∘ some) (d ω))
      ∂μ.restrict {ω | b ω ≠ none} := by
  rw [← lintegral_indicator (physical hd)]
  refine lintegral_congr_ae ?_
  filter_upwards [hd.inside] with ω hω
  have hr := zero hω.1 hω.2
  cases he : b ω with
  | none =>
    rw [Set.indicator_of_notMem (show ω ∉ {u | b u ≠ none} from not_not.mpr he)]
    simp [Volume.future,see_none G S hh hω.1 hr]
  | some i =>
    rw [Set.indicator_of_mem (show ω ∈ {u | b u ≠ none} from by simp [he])]
    simp only [he,Option.getD_some,Volume.future,Function.comp_apply]
    apply congrArg ENNReal.ofReal
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [reading G S hh hr i (P j)
      (show Measurable (fun r : Option I → ℝ => p ω (some (P k)) - r (some (P k))) from
        measurable_const.sub (measurable_pi_apply _))]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase
