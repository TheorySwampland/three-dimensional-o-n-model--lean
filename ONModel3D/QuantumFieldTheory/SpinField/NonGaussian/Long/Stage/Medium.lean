module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Result

/-! Select the charge exponent and the shell clock at long records only. Neither comparison uses a uniform lower bound at all internal scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

variable {K δ η ξ A d C τ : ℝ} {k₀ k J N D L i : ℕ} {l : List Segment}
open Critical (Spacing)
variable {F : Spacing → SpinConfiguration 2 → Field 2}

theorem comparisons (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (he : 0 < ε) (u : ℕ) :
    ∃ (d ρ U M : ℝ), 0 < d ∧ 0 ≤ ρ ∧ 0 < U ∧ 0 < M ∧ Layer.Rate ν ρ M ∧
      ∀ k : ℕ, ∀ᶠ v : ℕ in atTop, Medium ν η d ρ U ε u k v := by
  let σ := 5/2 - η
  have hl : 3/2 < σ := by unfold σ; linarith only [hη']
  have hu : σ < 3 := by unfold σ; linarith only [hη]
  have hs : 0 ≤ σ := (by norm_num : (0:ℝ) ≤ 3/2).trans hl.le
  obtain ⟨P,hP,hsteps,_⟩ := records_of_vanishing hν hF hW
  obtain ⟨C,hC,hreg⟩ := (Qualification.free hν hP hs hu).2 hsteps (1+η) (by positivity)
    (by unfold σ; linarith only [hη])
  obtain ⟨r,hr,hr',A,hA,ht⟩ := Layer.fast_of_wick hν hF hW hl hu hC he
  obtain ⟨m,hm,hRate⟩ := Layer.rate hν (hs.trans hr.le) hr'
  obtain ⟨b,hb,hmean⟩ := Local.mean hν
  refine ⟨b,r,A,m,hb,hs.trans hr.le,hA,hm,hRate,fun k => ?_⟩
  filter_upwards [hmean,hreg,ht k,eventually_ge_atTop (u+k)] with v hv hg hf hk ho
  exact ⟨hv (ho.of_le (by linarith only [hη])),hf (hg ho),hk⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
