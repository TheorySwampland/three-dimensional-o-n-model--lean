module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Integral.Bend
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Pay both orientations from one shifted radial integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral

open Real Set Filter MeasureTheory
open Tip (angleOf bend)
open Strong.Hinge (Paid Priced Average zone)
open Latitude (widths)
open scoped Topology NNReal ENNReal

variable {r u v l w L t X A B C h δ : ℝ} {e : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

def Receipt (P : ℝ → ℝ → Prop) (c : ℝ) :=
  ∃ g : ℝ → ℝ, IntegrableOn g widths ∧ (∫ r in widths, g r) ≤ c ∧
    ∀ᵐ r : ℝ ∂volume.restrict widths, 0 ≤ g r ∧ P r (g r)

theorem transfer {P : ℝ → ℝ → Prop} (h : Average P C) (hu : |u| ≤ 1/100) :
    Receipt (fun r => P (reading u r)) C := by
  obtain ⟨β,_,hi,hn,he,ha⟩ := h
  have hh := hi.mono_measure (measure hu)
  have hj := integral_mono_measure (measure hu) (.of_forall hn) hi
  rw [integral_map (meas u).aemeasurable hh.aestronglyMeasurable] at hj
  refine ⟨β ∘ reading u,hh.comp_aemeasurable (meas u).aemeasurable,hj.trans he,?_⟩
  filter_upwards [ae_of_ae_map (meas u).aemeasurable (ha.filter_mono (ae_mono (measure hu))),
    ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo)] with r hr hr'
  have hh : |reading u r| ≤ 10 := (curvature hr' hu true).2
  exact ⟨hn _,hr (show reading u r ∈ zone from by
    constructor <;> linarith only [abs_le.mp hh])⟩

def Both (x : H) (M : Set ℂ → VonNeumannAlgebra H) (l w u r c : ℝ) :=
  Paid x M l w (reading u r) c ∧ Paid x M l w (-reading u r) c

theorem both (h : Average (Paid x M l w) C) (hu : |u| ≤ 1/100) :
    Receipt (Both x M l w u) (2*C) := by
  obtain ⟨f,hf,ha,hf'⟩ := transfer h hu
  obtain ⟨g,hg,hb,hg'⟩ := transfer h.reverse hu
  refine ⟨fun r => f r + g r,hf.add hg,?_,?_⟩
  · rw [integral_add hf hg]
    linarith only [ha,hb]
  filter_upwards [hf',hg'] with r hr hr'
  exact ⟨add_nonneg hr.1 hr'.1,hr.2.mono (le_add_of_nonneg_right hr'.1),
    hr'.2.mono (le_add_of_nonneg_left hr.1)⟩

theorem Both.get {y : ℝ} (d : Both x M l w u r C) (e : Bool) (h : C ≤ y) :
    Paid x M l w (sign e (reading u r)) y ∧ Paid x M l w (-sign e (reading u r)) y := by
  cases e
  · simpa only [sign,Bool.false_eq_true,ite_false,neg_neg] using And.intro (d.2.mono h) (d.1.mono h)
  exact ⟨d.1.mono h,d.2.mono h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral
end
