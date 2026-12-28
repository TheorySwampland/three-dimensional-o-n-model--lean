module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Window.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change

/-! Existence of a fixed positive finite alphabet from a Gaussian
experiment in one free reference box. A first moment bound on the
local window vector allows the same table at every lattice spacing.
A single uniform reserve covers perturbations of the discrete law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Window

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Quantize (Plan)
open Layer.Band (domain)
open Change (free factor)
local notation "Ω" => SpinConfiguration 2

variable {U E H I : Type} [NormedAddCommGroup U] [MeasurableSpace U]
    [MeasurableSpace E] [MeasurableSpace H] [Fintype I] [DecidableEq I]
    {F : U → E → I × Fin 2 → ℝ} {K M δ ε : ℝ} {π : Measure E} [IsProbabilityMeasure π]
    {c v : Site} {L : ℕ} (X : Window U c L)

def Moment (v : Site) (K : ℝ) : Prop :=
  Integrable (fun σ => ‖X.localRead v σ‖) (free c L v).toMeasure ∧
    (∫ σ, ‖X.localRead v σ‖ ∂(free c L v).toMeasure) ≤ K

theorem mean_loss [Fintype H] [MeasurableSingletonClass H] (P : Plan H π)
    (hF : Measurable (Function.uncurry F)) (hM : 0 < M) (hd : 0 ≤ δ)
    (hp : ∀ u : Near → U, ‖u‖ ≤ M → loss P F u ≤ δ) (hx : X.Moment v K) :
    (∫ σ, loss P F (X.localRead v σ) ∂(free c L v).toMeasure) ≤ δ + 2 / M * K := by
  have hi := hx.1.const_mul (2/M)
  refine (integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg P F _)
    ((integrable_const δ).add hi) ?_).trans ?_
  · refine .of_forall fun σ => ?_
    change loss P F (X.localRead v σ) ≤ δ + 2 / M * ‖X.localRead v σ‖
    by_cases h : ‖X.localRead v σ‖ ≤ M
    · exact (hp _ h).trans (le_add_of_nonneg_right (by positivity))
    have h' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ 2 / M by positivity)
    rw [div_mul_cancel₀ _ hM.ne'] at h'
    exact ((loss_max hF P _).trans h').trans (le_add_of_nonneg_left hd)
  rw [integral_add' (integrable_const δ) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.2 (by positivity))

variable [ProperSpace U] [BorelSpace U] [MetricSpace E] [CompactSpace E] [BorelSpace E]

theorem fixed (π : Measure E) [IsProbabilityMeasure π] [Measure.IsOpenPosMeasure π]
    (hF : Continuous (Function.uncurry F)) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ (S : Finset E) (P : Plan ↥S π), ∀ {c : Site} {L n : ℕ} (X : Window U c L), 4 ≤ n →
      (∀ v ∈ domain n, X.Moment v K) →
      (∀ v ∈ domain n, X.Trial π hF.measurable v (ε / 2 / Block.pinCost)) →
      (X.sensor P hF.measurable).Small n (domain n) ε := by
  let d := ε / 2 / factor
  have hf := Change.factor_pos
  have hb := Block.pinCost_pos
  have hd : 0 < d := by unfold d; positivity
  let r := (2 * K + 1) / (d / 2)
  have hr : 0 < r := by unfold r; positivity
  have hs : d / 2 + 2 / r * K ≤ d := by
    have hu : 2 / r * K ≤ d/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hr]
      unfold r
      rw [mul_div_cancel₀ _ (half_pos hd).ne']
      exact le_add_of_nonneg_right zero_le_one
    exact (add_le_add le_rfl hu).trans_eq (add_halves d)
  obtain ⟨S,P,hp⟩ := select π hF r (half_pos hd)
  refine ⟨S,P,?_⟩
  intro c L n X hn hm hg v hv
  have he := (X.mean_loss P hF.measurable hr (half_pos hd).le hp (hm v hv)).trans hs
  refine (X.estimate hF.measurable P hn hv (by positivity) (hg v hv) he).trans_eq ?_
  unfold d
  rw [mul_div_cancel₀ _ hb.ne',mul_div_cancel₀ _ hf.ne',add_halves]

theorem stable (π : Measure E) [IsProbabilityMeasure π] [Measure.IsOpenPosMeasure π]
    (hF : Continuous (Function.uncurry F)) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ (S : Finset E) (P : Plan ↥S π) (d : ℝ), 0 < d ∧
      ∀ {c : Site} {L n : ℕ} (X : Window U c L), 4 ≤ n →
      (∀ v ∈ domain n, X.Moment v K) →
      (∀ v ∈ domain n, X.Trial π hF.measurable v (ε / 2 / 2 / Block.pinCost)) →
      ∀ Q : Sensor (P.Alphabet (I × Fin 2)) c L,
        Q.Close (X.sensor P hF.measurable) (domain n) d → Q.Small n (domain n) ε := by
  obtain ⟨S,P,hp⟩ := fixed π hF hK (half_pos hε)
  obtain ⟨d,hd,ht⟩ := Sensor.stable hε
  exact ⟨S,P,d,hd,fun X hn hm hg _ hq => ht hq (hp X hn hm hg)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Window
end
