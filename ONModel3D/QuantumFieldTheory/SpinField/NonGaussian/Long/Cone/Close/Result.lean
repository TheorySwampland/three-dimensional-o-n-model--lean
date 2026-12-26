module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Limit

/-! The state limit for joint harmonic limits. The first mark and the terminal vertex have one measure in the inner ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory Filter
open State (Arrival Bridged potential StateLimit)
open Long.Cone.Flow (Ended Carried)
open Height.Wave (Space)
open Threshold Harmonic
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α ρ : ℝ} {v : ℕ → ℕ} {M : ℕ}

theorem dress (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α) :
    Dress (potential α (Pair.profile ν atTop v .magnetic))
      (Kernel.lift α (Pair.profile ν atTop v .magnetic)) :=
  ⟨Kernel.magnetic_green h hη hη' hα,fun _ hx => (ite_eq_right hx).symm⟩

/-- Joint readings of fixed windows suffice for the clocks centred at the terminal vertex. -/
theorem state_limit_on {P : ℕ → Prop} {r : State.Demand} (hr : r.Ample) (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hη' : η < 1/8)
    (hM : 7 ≤ M)
    (h : ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v → (∀ᶠ i in atTop, P (v i)) →
      ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
      ∀ S : ℕ → Arrival, (∀ i, (S i).Ready M (v i)) → (∀ i, (S i).Wide r (v i)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν ρ (v i) ε) →
        ∃ α : ℝ, 0 < α ∧ Bridged (potential α (Pair.profile ν atTop v .magnetic)) ∧
        ∃ h₀ k : Measure Space, Ended ν v 𝒰 S h₀ ∧
          Carried ν v 𝒰 S (potential α (Pair.profile ν atTop v .magnetic)) k ∧
          k.restrict (Metric.ball 0 7) = h₀.restrict (Metric.ball 0 7)) :
    State.StateOn ν η M ρ P := by
  refine ⟨r,hr,fun v hj hv 𝒰 hu S hS hw he => ?_⟩
  obtain ⟨α,hα,hb,h₀,k,hk,hc,hr⟩ := h v hj hv 𝒰 hu S hS hw he
  have : IsFiniteMeasure h₀ := ⟨hk.1.trans_lt ENNReal.one_lt_top⟩
  exact ⟨α,hα,hb,h₀,hk.1,fun f w hf hw j =>
    moments (dress hj hη hη' hα) hν hM hS hk (carries_of_ball hc hr) hf hw j⟩

theorem state_limit {r : State.Demand} (hr : r.Ample) (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hη' : η < 1/8)
    (hM : 7 ≤ M)
    (h : ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v →
      ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
      ∀ S : ℕ → Arrival, (∀ i, (S i).Ready M (v i)) → (∀ i, (S i).Wide r (v i)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν ρ (v i) ε) →
        ∃ α : ℝ, 0 < α ∧ Bridged (potential α (Pair.profile ν atTop v .magnetic)) ∧
        ∃ h₀ k : Measure Space, Ended ν v 𝒰 S h₀ ∧
          Carried ν v 𝒰 S (potential α (Pair.profile ν atTop v .magnetic)) k ∧
          k.restrict (Metric.ball 0 7) = h₀.restrict (Metric.ball 0 7)) :
    StateLimit ν η M ρ :=
  by
    obtain ⟨d,hd,hD⟩ := state_limit_on (P := Long.Profile.Selected ν η) hr hν hη hη' hM
      (fun v hv _ => h v hv)
    exact ⟨d,hd,fun v hv => hD v hv hv.selected⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
