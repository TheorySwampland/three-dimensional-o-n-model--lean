module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Independent.Test

/-! Testing orthogonality on each magnetic event of the open band
identifies the conditional product for unit observations. -/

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

open Recovery.Separation.Independent (test_iff)

theorem Divides.unit (h : Divides μ q U V W B L R S)
    (hρ : Coupled μ U ρ) (hr : Restores μ U) (hm : Moments μ)
    (hx : Measurable[info V] X) (hu : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1)
    (hy : Measurable[info W] Y) (hv : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 1) :
    μ.toMeasure[X * Y | info B] =ᵐ[μ.toMeasure]
      μ.toMeasure[X | info B] * μ.toMeasure[Y | info B] := by
  have hX : UnitTest X := ⟨hx.mono (info_le V) le_rfl,hu⟩
  have hY : UnitTest Y := ⟨hy.mono (info_le W) le_rfl,hv⟩
  rw [mul_comm X Y,mul_comm (μ.toMeasure[X | info B])]
  refine (test_iff (hY.two _) (hX.two _)).mpr fun s hs => ?_
  let F := s.indicator (fun _ => (1:ℝ))
  have hf : Measurable[info B] F := measurable_const.indicator hs
  have hF : UnitTest F := by
    refine ⟨hf.mono (info_le B) le_rfl,fun ω => ?_⟩
    by_cases hw : ω ∈ s <;> simp [F,hw]
  have ha := (restore hρ hr hm h.right hy hv).mul
    (restore hρ hr hm h.middle hf hF.2) hY hF
  have hg := hY.mul hF
  have ht := h.transfer hρ hr hm hx hu hg ha
  have ht₀ := (integral_sub ((hX.mul hg).integrable μ.toMeasure)
    (((projected_unit μ B X).mul hg).integrable μ.toMeasure)).trans (sub_eq_zero.mpr ht)
  refine (integral_congr_ae ?_).trans ht₀
  filter_upwards [Recovery.Relay.Label.condExp_unit (μ := μ.toMeasure) (info_le B) hX.1 hu]
    with ω hω
  simp only [projected,Function.comp_apply,clip_eq hω.1 hω.2,Pi.mul_apply,← sub_mul]
  by_cases hw : ω ∈ s <;> simp [F,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
