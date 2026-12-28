module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Back
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Ahead

/-! A common tolerance for the three kinds of arrival paths.
Extend the intact chart before applying the estimates for chosen sets.
The panel weights and the active vertex have the same readings in
the extended chart and in the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter NonGaussian
open NearLeg (width)
open Qualification (amplitude)
open Long.Cone.State (Window)
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {η p C : ℝ} {P : ℕ → Prop}

/-- One tolerance per scale works for every graph and every selected joint limit. -/
theorem ways_state_on (hν : IsFreeBoundaryState betaChi ν) (hw : Long.Profile.Scope ν η P)
    (hη : 0 < η) (_hη' : η < 1/8) (hp : 0 ≤ p) (hp' : p < 3) (hC : 0 ≤ C) (hM : 16 ≤ M)
    (hwidth : ∀ᶠ i : ℕ in atTop, P i → width ν p i ≤ C * amplitude ν (2^i)) :
    ∃ r : ℕ → ℝ, (∀ v, 0 < r v) ∧ ∃ ρ : ℝ, 8 < ρ ∧ ρ < 16 ∧
      ∀ v : ℕ → ℕ, Harmonic.Limit.Joint ν η atTop v → (∀ᶠ i in atTop, P (v i)) →
        ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
          ∀ (S : ℕ → Arrival) (hS : ∀ i, (S i).Ready M (v i)),
            (∀ i, (S i).Bounds ν (v i)) → (∀ i, Local.Interior ν (S i) (v i) (r (v i))) →
            Shortage ν v S 𝒰 →
            (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν p (v i) ε) →
              Local.Ways hν v S (fun i => (hS i).nonneg) 𝒰 ρ := by
  obtain ⟨p₀,A,hp₀,hp₁,hA,hrec⟩ := Long.Cone.Calm.exists_record_on hν hw hη.le
  let d (k : ℕ) := precision (A := A) hν hp₀ hp₁ k
  let r (k : ℕ) := min (Local.allowance hν hp hp' k) (d k).choose
  have hr (k : ℕ) : 0 < r k := lt_min (Local.allowance_pos hν hp hp' k) (d k).choose_spec.1
  have hρ : (9 : ℝ) < 16 := by norm_num
  refine ⟨r,hr,9,by norm_num,hρ,?_⟩
  intro v hj hv 𝒰 hu S hS hb hi hshort he
  have hwi : ∀ᶠ i in (𝒰 : Filter ℕ), width ν p (v i) ≤ C * amplitude ν (2^(v i)) := by
    filter_upwards [hu (hj.grows.eventually hwidth),hu hv] with i h₁ h₂ using h₁ h₂
  have ha (i : ℕ) : Local.Interior ν (S i) (v i) (Local.allowance hν hp hp' (v i)) :=
    (hi i).mono (hr _) (min_le_left _ _)
  let T : ∀ i, Extension (S i) M (v i) := fun i => Classical.choice (Extension.exists_of_ready (hS i))
  let R (i : ℕ) := (T i).relabel
  have hR (i : ℕ) : (R i).Ready M (v i) := (T i).ready hM (hS i)
  have hfit : ∀ᶠ i in (𝒰 : Filter ℕ), Fit ν p₀ A M (R i) (v i) := by
    filter_upwards [hu (hj.grows.eventually hrec),hu hv] with i h₁ h₂
    exact (d (v i)).choose_spec.2 (hr _) (min_le_right _ _) (hR i) (T i).inverse
      ((T i).bounds hM (hb i)) ((T i).interior hM (hi i)) (h₁ h₂).1 (h₁ h₂).2
  have hraw {f} (hf : Window f 9) :
      (fun i => (media hν v R (fun i => (hR i).nonneg) i).raw f) =
      fun i => (media hν v S (fun i => (hS i).nonneg) i).raw f :=
    funext fun i => (T i).raw_eq hν (hS i).nonneg hM hρ hf
  refine ways_of_chosen hν hj hη.le hu hp hp' hM hρ hC hS ha hb hwi hshort he ?_ ?_
  · intro σ K hK hσ f hf
    have hσ' : ∀ᶠ i in (𝒰 : Filter ℕ), inflow (R i) (v i) (σ i) ≤ K := by
      filter_upwards [hσ] with i h
      simpa only [inflow,R,(T i).panel_eq hM] using h
    have hc := chosen_local_of_fit hν hp₀ hp₁ hA hj hu hM hρ hR hfit (σ := σ) hK hσ' hf
    rw [hraw hf] at hc
    exact chosen_of_extension hν (fun i => (hS i).nonneg) T hM hρ hc
  · intro f hf
    have hs : (source hν v R fun i => (hR i).nonneg) =
        source hν v S fun i => (hS i).nonneg := by
      funext i x
      exact congrArg ENNReal.ofReal (congrFun ((T i).active_eq hM) x)
    have hc := chosen_back_of_fit hν hp₀ hp₁ hA hj hu hM hρ hR hfit hf
    rw [hraw hf,hs] at hc
    exact chosen_of_extension hν (fun i => (hS i).nonneg) T hM hρ hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
