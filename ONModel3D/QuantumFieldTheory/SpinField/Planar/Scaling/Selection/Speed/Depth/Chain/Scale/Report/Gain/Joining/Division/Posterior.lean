module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Product
import Mathlib.Tactic.Linarith

/-! A bounded word of the band can only test the magnetic record
of that band. This cancellation is exact at each fine mesh. -/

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

theorem local_value (P : Sensor (Field 2) A) (hg : Reads V₂ g)
    (hB : ∀ i ∈ V₂, ∀ a, Measurable[info B] fun ω => (P.read ω i).mass a) :
    Measurable[info B] (value P g) := by
  obtain ⟨G,hG⟩ := Carrier.Spin.read_word hg.support
  rw [value_word P hG]
  refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ measurable_const
  change Measurable[info B] fun ω => ∏ i : ↥V₂, (P.read ω i.val).mass (y i)
  exact Finset.measurable_prod _ fun i _ => hB i.val i.property _

omit [IsProbabilityMeasure ρ] in
theorem weighted (hρ : Coupled μ U ρ) (hx : UnitTest X) (hg : Reads V₂ g) (n : ℕ) :
    (∫ p, X p.1 * g (letters n p) ∂ρ) = ∫ ω, X ω * value (U n) g ω ∂μ.toMeasure := by
  have hx' : UnitTest (X ∘ (Prod.fst : Field 2 × (Site → A) → _)) := hx.comp measurable_fst
  have hg' : UnitTest (g ∘ (Prod.snd : Field 2 × (Site → A) → _)) :=
    (unit_word hg).comp measurable_snd
  have hi : Integrable (fun p : Field 2 × (Site → A) => X p.1 * g p.2) (joint (U n) μ) :=
    (hx'.mul hg').integrable _
  refine (pull (hρ.pair n) hi.aestronglyMeasurable).trans
    ((Measure.integral_compProd hi).trans (integral_congr_ae (.of_forall fun ω => ?_)))
  exact integral_const_mul (μ := (U n).given ω) (X ω) g

theorem Close.weight (h : Close ρ n X f ε) (hρ : Coupled μ U ρ) (hd : (U n).draw μ = q)
    (hx : UnitTest X) (hf : UnitTest f) (hg : Reads V₂ g) :
    |(∫ ω, X ω * value (U n) g ω ∂μ.toMeasure) - expect q (f*g)| ≤ ε := by
  have hg' := unit_word hg
  have hx' : UnitTest (X ∘ (Prod.fst : Space A → _)) := hx.comp measurable_fst
  have hv := hf.comp (measurable_letters n)
  have hw := hg'.comp (measurable_letters n)
  rw [← weighted hρ hx hg,expect,← pull (hρ.word hd) (hf.mul hg').1.aestronglyMeasurable]
  refine (integral_distance ((hx'.mul hw).integrable ρ) ((hv.mul hw).integrable ρ)).trans ?_
  have ha := (((hx'.mul hw).integrable ρ).sub ((hv.mul hw).integrable ρ)).abs
  have hb := ((hx'.integrable ρ).sub (hv.integrable ρ)).abs
  refine (integral_mono ha hb ?_).trans h
  intro p
  simp only [Pi.sub_apply,Pi.mul_apply,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw.bound p)

def projected (μ : FieldLaw 2) (B : Set (Point 2)) (X : Field 2 → ℝ) :=
  clip ∘ (μ.toMeasure[X | info B])

theorem projected_measurable (μ : FieldLaw 2) (B : Set (Point 2)) (X : Field 2 → ℝ) :
    Measurable[info B] (projected μ B X) :=
  measurable_clip.comp stronglyMeasurable_condExp.measurable

theorem projected_unit (μ : FieldLaw 2) (B : Set (Point 2)) (X : Field 2 → ℝ) :
    UnitTest (projected μ B X) :=
  ⟨(projected_measurable μ B X).mono (info_le B) le_rfl,fun _ => ⟨clip_nonneg _,clip_le_one _⟩⟩

theorem cancel (hx : UnitTest X) {G : Field 2 → ℝ}
    (hg : UnitTest G) (hB : Measurable[info B] G) :
    (∫ ω, X ω * G ω ∂μ.toMeasure) =
      ∫ ω, projected μ B X ω * G ω ∂μ.toMeasure := by
  apply sub_eq_zero.mp
  refine (integral_sub ((hx.mul hg).integrable μ.toMeasure)
    (((projected_unit μ B X).mul hg).integrable μ.toMeasure)).symm.trans ?_
  simp only [Pi.mul_apply,← sub_mul]
  exact Recovery.Relay.Label.integral_centered_mul (info_le B) hx.1 hx.2 hB (.of_forall hg.bound)

theorem posterior (hρ : Coupled μ U ρ) (hd : (U n).draw μ = q)
    (hx : UnitTest X) (hg : Reads V₂ g)
    (hm : ∀ i ∈ V₂, ∀ a, Measurable[info B] fun ω => ((U n).read ω i).mass a)
    {f' : (Site → A) → ℝ} (hf : UnitTest f) (hf' : UnitTest f')
    (h : Close ρ n X f ε) (h' : Close ρ n (projected μ B X) f' ε) :
    |expect q (f*g) - expect q (f'*g)| ≤ ε + ε := by
  have hh := local_value (U n) hg hm
  have hu : UnitTest (value (U n) g) := ⟨hh.mono (info_le B) le_rfl,value_unit _ hg⟩
  have h₁ := h.weight hρ hd hx hf hg
  have h₂ := h'.weight hρ hd (projected_unit μ B X) hf' hg
  rw [cancel hx hu hh,abs_sub_comm] at h₁
  exact (abs_sub_le ..).trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
