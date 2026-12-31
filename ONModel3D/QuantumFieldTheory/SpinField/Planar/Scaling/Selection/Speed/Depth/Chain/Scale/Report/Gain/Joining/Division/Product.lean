module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Products of unit observations are stable in mean absolute
error. The supports of their letter approximations are simply
united, so no independence of two uses of a letter is required. -/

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
variable {n : ℕ} {V₁ V₂ : Finset Site} {f g : (Site → A) → ℝ}

private theorem product_diff {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b - c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Close.mul {δ : ℝ} (h₁ : Close ρ n X f ε) (h₂ : Close ρ n Y g δ)
    (hX : UnitTest X) (hY : UnitTest Y) (hf : UnitTest f) (hg : UnitTest g) :
    Close ρ n (X*Y) (f*g) (ε+δ) := by
  have hx := hX.comp (measurable_fst (β := ℕ → Site → A))
  have hy := hY.comp (measurable_fst (β := ℕ → Site → A))
  have hv := hf.comp (measurable_letters n)
  have hw := hg.comp (measurable_letters n)
  have ha := ((hx.integrable ρ).sub (hv.integrable ρ)).abs
  have hb := ((hy.integrable ρ).sub (hw.integrable ρ)).abs
  have hc := (((hx.mul hy).integrable ρ).sub ((hv.mul hw).integrable ρ)).abs
  unfold Close
  refine le_trans ?_ (add_le_add h₁ h₂)
  refine le_trans ?_ (integral_add ha hb).le
  exact integral_mono hc (ha.add hb) (fun p => product_diff (hy.bound p) (hv.bound p))

theorem Available.mul (h₁ : Available ρ L X) (h₂ : Available ρ R Y)
    (hx : UnitTest X) (hy : UnitTest Y) :
    Available ρ (fun n => L n ∪ R n) (X*Y) := by
  intro ε he
  filter_upwards [h₁ _ (half_pos he),h₂ _ (half_pos he)] with n hn hn'
  obtain ⟨T,f,hT,hf,h₁'⟩ := hn
  obtain ⟨V,g,hV,hg,h₂'⟩ := hn'
  refine ⟨T ∪ V,f*g,?_,hf.mul hg,?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset_union hT hV
  have hh := h₁'.mul h₂' hx hy (unit_word hf) (unit_word hg)
  rwa [add_halves] at hh

theorem integral_distance {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {v w : Ω → ℝ} (hv : Integrable v ν) (hw : Integrable w ν) :
    |(∫ x, v x ∂ν) - ∫ x, w x ∂ν| ≤ ∫ x, |v x - w x| ∂ν := by
  rw [← integral_sub hv hw,← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

omit [Nonempty A] in
theorem Close.mean (h : Close ρ n X f ε) (hρ : Coupled μ U ρ) (hd : (U n).draw μ = q)
    (hx : UnitTest X) (hf : UnitTest f) :
    |(∫ ω, X ω ∂μ.toMeasure) - expect q f| ≤ ε := by
  rw [expect,← pull hρ.field hx.1.aestronglyMeasurable,
    ← pull (hρ.word hd) hf.1.aestronglyMeasurable]
  exact (integral_distance ((hx.comp measurable_fst).integrable ρ)
    ((hf.comp (measurable_letters n)).integrable ρ)).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
