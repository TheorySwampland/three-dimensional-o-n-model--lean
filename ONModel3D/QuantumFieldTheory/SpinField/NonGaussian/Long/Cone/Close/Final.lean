module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Contradiction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Region

/-! The simultaneous conclusions from the readings at single arrival states. The depth of the intact region precedes the wave parameters. The constant of the potential may depend on the joint limit and on the states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory Filter QFTInfra.WightmanAxiom
open State (Arrival Bridged potential StateLimit green)
open Long.Cone.Flow (Ended Carried)
open Height.Wave (Space)
open Critical Threshold Harmonic
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2}

/-- The readings at arrival states with vanishing relative damage and wide boxes follow one
potential. -/
def FollowedAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℕ) (ρ : ℝ) (r : State.Demand) (v : ℕ → ℕ) : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
  ∀ S : ℕ → Arrival, (∀ i, (S i).Ready M (v i)) → (∀ i, (S i).Wide r (v i)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν ρ (v i) ε) →
    ∃ α : ℝ, 0 < α ∧ Bridged (potential α (green ν v)) ∧
      ∃ h k : Measure Space, Ended ν v 𝒰 S h ∧ Carried ν v 𝒰 S (potential α (green ν v)) k ∧
        Full.Free ν v 𝒰 (potential α (green ν v)) α ∧
        Full.Inner ν v 𝒰 S (potential α (green ν v)) α

def Followed (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (M : ℕ) (ρ : ℝ) : Prop :=
  ∃ r : State.Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v →
    FollowedAt ν M ρ r v

def FollowedOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (M : ℕ) (ρ : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ r : State.Demand, r.Ample ∧ ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v →
    (∀ᶠ i in atTop, P (v i)) → FollowedAt ν M ρ r v

theorem cone_of_followed (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F)
    (h : ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ η : ℝ, 0 < η → η < 1/8 →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 3 ∧ Followed ν η M ρ) :
    ∀ᶠ K : ℝ in atTop, Long.Stage.ConeEstimate ν K := by
  obtain ⟨M₀,h⟩ := h
  obtain ⟨M₁,hf⟩ := Full.full hν
  refine State.cone_estimate hν hF hW ⟨max (max M₀ M₁) 7,fun η hη hη' => ?_⟩ potential_bound
  obtain ⟨ρ,hρ,hρ',r,ha,hr⟩ := h _ ((le_max_left ..).trans (le_max_left ..)) η hη hη'
  refine ⟨ρ,hρ,hρ',state_limit ha hν hη hη' (le_max_right ..) fun v hj 𝒰 hu S hS hw he => ?_⟩
  obtain ⟨α,hα,hb,h₀,k,hE,hC,hF₁,hI⟩ := hr v hj 𝒰 hu S hS hw he
  exact ⟨α,hα,hb,h₀,k,hE,hC,(hf _ ((le_max_right ..).trans (le_max_left ..)) η hη hη' v hj 𝒰
    inferInstance hu S hS α hα h₀ k hE hC hF₁ hI).1⟩

/-- The simultaneous conclusions hold as soon as a vanishing fourth cumulant forces the readings
at arrival states to follow one potential. -/
theorem exists_limit_of_followed
    (h : ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : Spacing → SpinConfiguration 2 → Field 2),
      IsFreeBoundaryState betaChi ν → IsNormalized ν F → VanishingFourth ν F →
        ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ η : ℝ, 0 < η → η < 1/8 →
          ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 3 ∧ Followed ν η M ρ) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2))
      (F : Spacing → SpinConfiguration 2 → Field 2)
      (a : ℕ → Spacing) (μ : FieldLaw 2) (S : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)),
      0 < betaChi ∧ IsFreeBoundaryState betaChi ν ∧ IsNormalized ν F ∧
      StrictAnti a ∧ (∀ j, (a j).val ≤ 1) ∧ IsSpinLimit ν F a μ S W ∧
      HasNonGaussianMarginal μ ∧ HasNonzeroTwoPoint (N := 2) W ∧
      HasNonzeroTruncatedFourPoint W ∧ HasStrictDeficit ν F a μ := by
  have hν := free_at_chi
  have hF := (Mesh.input_of_free hν).normalized
  obtain ⟨a,μ,S,W,hr⟩ := exists_limit_of_not_vanishing hν hF fun hW =>
    Height.contradiction hν hF hW (Long.Stage.all_long hν hF hW (cone_of_followed hν hF hW (h _ _ hν hF hW)))
  exact ⟨_,_,a,μ,S,W,betaChi_pos,hν,hF,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
