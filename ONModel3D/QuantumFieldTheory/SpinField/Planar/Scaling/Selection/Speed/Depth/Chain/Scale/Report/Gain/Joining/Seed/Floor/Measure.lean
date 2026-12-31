module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Finite.Table
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A one-letter likelihood comparison on finite boxes extends to
arbitrary measurable events, including a full exterior record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor

open Finset MeasureTheory Filter Reference
open Meet.Reading (event measurable_event project)
open Recovery.Letter (Word)
open scoped Classical ENNReal symmDiff

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ ν : Measure (Site → A)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}

private theorem finite_le
    (h : ∀ᶠ R : ℕ in atTop, ∀ x, c*μ.real (event (box R) x) ≤ ν.real (event (box R) x))
    {S : Set (Site → A)} (hs : S ∈ measurableCylinders (fun _ : Site => A)) :
    c*μ.real S ≤ ν.real S := by
  obtain ⟨s,T,_,rfl⟩ := (mem_measurableCylinders _).mp hs
  obtain ⟨R,hR,hr⟩ := (h.and (StatisticalMechanics.eventually_subset_box s)).exists
  let I := univ.filter fun x : Word A R => project hr x ∈ T
  have he : (box R).restrict (π := fun _ : Site => A) ⁻¹' (↑I : Set (Word A R)) = cylinder s T := by
    ext y
    simp only [Set.mem_preimage,mem_coe,I,mem_filter,mem_univ,true_and,mem_cylinder]
    rfl
  have hm (ρ : Measure (Site → A)) [IsFiniteMeasure ρ] :
      ∑ x ∈ I, ρ.real (event (box R) x) = ρ.real (cylinder s T) :=
    (sum_measureReal_preimage_singleton (μ := ρ) I
      (f := (box R).restrict (π := fun _ : Site => A))
      (fun x _ => measurable_event _ x)).trans (congrArg ρ.real he)
  rw [← hm μ,← hm ν,mul_sum]
  exact sum_le_sum fun _ _ => hR _

theorem measure_le (hc : 0 ≤ c)
    (h : ∀ᶠ R : ℕ in atTop, ∀ x, c*μ.real (event (box R) x) ≤ ν.real (event (box R) x))
    {S : Set (Site → A)} (hs : MeasurableSet S) : c*μ.real S ≤ ν.real S := by
  have hd : (μ+ν).MeasureDense (measurableCylinders (fun _ : Site => A)) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _ isSetAlgebra_measurableCylinders
      generateFrom_measurableCylinders.symm
  by_contra! hlt
  let ε := (c*μ.real S - ν.real S)/(c+1)
  have he : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨T,hT,ha⟩ := hd.approx S hs (measure_ne_top _ _) ε he
  have hb : (μ+ν).real (S ∆ T) < ε :=
    ENNReal.toReal_lt_of_lt_ofReal ha
  rw [measureReal_add_apply] at hb
  have ht := hd.measurable T hT
  have hm := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) hs.nullMeasurableSet ht.nullMeasurableSet
  have hn := abs_measureReal_sub_le_measureReal_symmDiff (μ := ν) hs.nullMeasurableSet ht.nullMeasurableSet
  have hu : μ.real S - μ.real T < ε :=
    (le_abs_self _).trans_lt (hm.trans_lt ((le_add_of_nonneg_right measureReal_nonneg).trans_lt hb))
  have hv : -(ν.real S - ν.real T) < ε :=
    (neg_le_abs _).trans_lt (hn.trans_lt ((le_add_of_nonneg_left measureReal_nonneg).trans_lt hb))
  have heq : ε*(c+1) = c*μ.real S - ν.real S := div_mul_cancel₀ _ (by positivity)
  linarith only [heq,mul_le_mul_of_nonneg_left hu.le hc,hv,finite_le h hT]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor
end
