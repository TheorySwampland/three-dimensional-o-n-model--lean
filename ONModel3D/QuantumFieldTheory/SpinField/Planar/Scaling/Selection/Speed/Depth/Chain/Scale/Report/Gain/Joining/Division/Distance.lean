module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A unit-valued magnetic reading can be approximated by unit-valued
letter tests. Clipping after the continuous test preserves the bound
even on words of arbitrarily small probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open Filter MeasureTheory Reference Reflect.Readout
open QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_le record)
open Carrier.Spin (joint hidden visible letter word_measurable word_bounded word_integrable)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}
open Recovery.Relay.Label (clip clip_nonneg clip_le_one measurable_clip clip_eq)
open Recovery.Separation.Transfer (product_bound)

variable {ρ : Measure (Space A)} [IsProbabilityMeasure ρ]
    {V W B : Set (Point 2)} {L R : ℕ → Set Site} {S : ℕ → Finset Site}
    {X Y : Field 2 → ℝ} {ε : ℝ} [Nonempty A]

def UnitTest {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

namespace UnitTest

variable {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}

theorem bound (h : UnitTest f) (x : Ω) : |f x| ≤ 1 :=
  (abs_of_nonneg (h.2 x).1).trans_le (h.2 x).2

theorem two (h : UnitTest f) (ν : Measure Ω) [IsFiniteMeasure ν] : MemLp f 2 ν :=
  MemLp.of_bound h.1.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (h.bound x))

theorem integrable (h : UnitTest f) (ν : Measure Ω) [IsFiniteMeasure ν] : Integrable f ν :=
  (h.two ν).integrable one_le_two

theorem mul (h : UnitTest f) (hg : UnitTest g) : UnitTest (f*g) :=
  ⟨h.1.mul hg.1,fun x => ⟨mul_nonneg (h.2 x).1 (hg.2 x).1,
    (mul_le_of_le_one_right (h.2 x).1 (hg.2 x).2).trans (h.2 x).2⟩⟩

theorem comp {Λ : Type} [MeasurableSpace Λ] (h : UnitTest f)
    {k : Λ → Ω} (hk : Measurable k) : UnitTest (f ∘ k) :=
  ⟨h.1.comp hk,fun _ => h.2 _⟩

end UnitTest

theorem unit_word {V : Finset Site} {f : (Site → A) → ℝ} (hf : Reads V f) : UnitTest f :=
  ⟨word_measurable hf.support,fun x => ⟨hf.pos x,hf.unit x⟩⟩

theorem clip_distance {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (y : ℝ) :
    |x - clip y| ≤ |x-y| := by
  rcases le_total y 0 with h|h
  · rw [clip,min_eq_right (h.trans zero_le_one),max_eq_left h,
      sub_zero,abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr (h.trans hx.1))]
    linarith
  rcases le_total y 1 with h'|h'
  · rw [clip_eq h h']
  rw [clip,min_eq_left h',max_eq_right zero_le_one,abs_of_nonpos (sub_nonpos.mpr hx.2),
    abs_of_nonpos (sub_nonpos.mpr (hx.2.trans h'))]
  linarith

theorem first_le {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ x, |f x - g x| ∂ν) ≤ Real.sqrt (∫ x, (f x - g x)^2 ∂ν) := by
  simpa using product_bound (hf.sub hg) (memLp_const (1:ℝ))

theorem integral_triangle {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) :
    (∫ x, |f x - h x| ∂ν) ≤ (∫ x, |f x - g x| ∂ν) + ∫ x, |g x - h x| ∂ν := by
  refine le_trans ?_ (integral_add (hf.sub hg).abs (hg.sub hh).abs).le
  exact integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    (fun x => abs_sub_le _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
