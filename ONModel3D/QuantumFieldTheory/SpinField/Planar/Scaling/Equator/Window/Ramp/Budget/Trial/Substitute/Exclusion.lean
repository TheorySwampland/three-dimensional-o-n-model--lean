module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Flag

/-! The exceptional wall decision can depend jointly on the exact wall
and all noisy answers already seen. Both posterior bad probabilities
are averaged under the actual experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

/-- The decision to exclude an input is determined by the old records
and the wall. The terminal is not inspected in this decision. -/
structure Exclusion (L Z : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (E : Set Sample) : Prop where
  measurable : MeasurableSet E
  uses : On (L ∪ Z) D A (fun p => p ∈ E)

def good (E : Set Sample) (Z : Finset Site) (p : Sample) : Set (Pattern 2 Z) :=
  {z | fill Z (p,z) ∉ E}

variable {E : Set Sample}

namespace Exclusion

variable (e : Exclusion L Z D A E)
include e

theorem mono (hl : L ⊆ J) : Exclusion J Z D A E :=
  ⟨e.measurable, fun p q hs => e.uses p q (fun i hi =>
    hs i (union_subset_union hl (Subset.refl _) hi))⟩

theorem measurable_good (p : Sample) : MeasurableSet (good E Z p) :=
  ((Magnetic.measurable_fill Z).comp measurable_prodMk_left)
    e.measurable.compl

theorem good_on : On L D A (good E Z) := by
  intro p q hs hn hm
  ext z
  exact not_congr (Iff.of_eq (e.uses _ _ (fill_union hs z) hn hm))

theorem observe (h : History ν U L Z D A) (X : ℝ)
    {f : Sample → ℝ} (hf : Measurable f) (hu : On (L ∪ Z) D A f)
    (hi : Integrable f (Magnetic.law ν X A)) :
    let g := fun p => ∫ z in (good E Z p)ᶜ, f (fill Z (p,z)) * (h.prior X p).d z
      ∂reference 2 Z
    Integrable g (Magnetic.law ν X A) ∧
      (∫ p, g p ∂Magnetic.law ν X A) = ∫ p in E, f p ∂Magnetic.law ν X A := by
  have he : On (L ∪ Z) D A (E.indicator f) := by
    intro p q hs hn hm
    have hiff : p ∈ E ↔ q ∈ E := Iff.of_eq (e.uses p q hs hn hm)
    by_cases hx : p ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx), hu p q hs hn hm]
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
  have hr (p : Sample) :
      (∫ z, E.indicator f (fill Z (p,z)) * (h.prior X p).d z ∂reference 2 Z) =
      ∫ z in (good E Z p)ᶜ, f (fill Z (p,z)) * (h.prior X p).d z ∂reference 2 Z := by
    rw [← integral_indicator (e.measurable_good p).compl]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases hz : fill Z (p,z) ∈ E <;> simp [good,hz]
  have ha := h.average X (hf.indicator e.measurable) he (hi.indicator e.measurable)
  dsimp only at ha
  simp only [hr, integral_indicator e.measurable] at ha
  exact ha

/-- The two versions of the wall prior give the same averaged bad
probability when applied to the same decision. -/
theorem probability (h : History ν U L Z D A) (X : ℝ) :
    let f := fun p => (h.prior X p).share (good E Z p)ᶜ
    Integrable f (Magnetic.law ν X A) ∧
      (∫ p, f p ∂Magnetic.law ν X A) = (Magnetic.law ν X A).real E := by
  have he := e.observe h X (f := fun _ => 1) measurable_const
    (fun _ _ _ _ _ => rfl) (integrable_const _)
  simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Prior.share] using he

theorem excluded (h : History ν U L Z D A) (h' : History ν U (L ∪ P) Z D A) (X : ℝ) :
    let f := fun p => (h'.prior X p).excluded (h.prior X p) (good E Z p)
    Integrable f (Magnetic.law ν X A) ∧ (∫ p, f p ∂Magnetic.law ν X A) =
      ∫ p in E, gain ν X U L P Z D A p ∂Magnetic.law ν X A := by
  have he := (e.mono subset_union_left).observe h' X (gain_measurable ..)
    (h.gain_on h' X) (gain_integrable ..)
  dsimp only at he
  simpa only [Prior.excluded, h.gain_fill h', Real.log_div ((h'.prior X _).pos _).ne'
    ((h.prior X _).pos _).ne', mul_comm] using he

end Exclusion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
