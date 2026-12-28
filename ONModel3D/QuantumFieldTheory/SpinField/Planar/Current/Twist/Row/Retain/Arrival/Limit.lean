module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow.Definition

/-! The window conditions can now test the graph and chart themselves.
They are kept separate from positive mass and the small terminal loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge
open Long.Cone.State (Window potential Bridged chain place smear)
open Height.Wave (Space)
open scoped Topology ENNReal

abbrev Demand := ℕ → Arrival → Prop

def Wide (S : Arrival) (r : Demand) (v : ℕ) : Prop := r v S

abbrev TimeLaw (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℕ) (ρ : ℝ)
    (r : Demand) (v : ℕ → ℕ) : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
  ∀ S : ℕ → Arrival, (∀ i, (S i).Ready M (v i)) → (∀ i, (S i).Wide r (v i)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν ρ (v i) ε) →
    ∃ α : ℝ, 0 < α ∧ Bridged (potential α (Harmonic.Pair.profile ν atTop v .magnetic)) ∧
    ∃ h : Measure Space, h Set.univ ≤ 1 ∧
      ∀ f w : Space → ℝ, Window f 5 → Window w 2 → ∀ j : ℕ,
        Tendsto (fun i => (S i).moment ν (v i) f w j) 𝒰
          (𝓝 (chain (potential α (Harmonic.Pair.profile ν atTop v .magnetic)) w (smear f h) j))

/-- Require the time law along joint limits eventually in a specified family. -/
def LimitOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (M : ℕ) (ρ : ℝ)
    (r : Demand) (P : ℕ → Prop) : Prop :=
  ∀ v : ℕ → ℕ, Harmonic.Limit.Joint ν η atTop v →
    (∀ᶠ i in atTop, P (v i)) → TimeLaw ν M ρ r v

theorem LimitOn.mono {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ρ : ℝ}
    {L M : ℕ} {P : ℕ → Prop} {r t : Demand} (h : LimitOn ν η L ρ r P)
    (hl : L ≤ M) (ht : ∀ v S, t v S → r v S) : LimitOn ν η M ρ t P :=
  fun v hj hv u hu S hs hw => h v hj hv u hu S (fun i => (hs i).mono hl)
    (fun i => ht _ _ (hw i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
