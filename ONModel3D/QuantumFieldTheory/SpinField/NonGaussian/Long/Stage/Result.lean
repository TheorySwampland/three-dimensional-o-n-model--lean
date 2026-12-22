module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Medium
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Result

/-! Long retention from the exponential cone estimate. All volume thresholds, wave parameters and clock comparisons are selected in their budget order. -/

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
open Critical (Spacing slidingConstant slidingConstant_pos)
variable {F : Spacing → SpinConfiguration 2 → Field 2}

def ConeEstimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : ℝ) :=
  ∀ D L : ℕ, K+2 ≤ D → 2*D ≤ L →
    ∀ k₀ : ℕ, 0 < k₀ →
    ∀ η : ℝ, 0 < η → η < 1/8 →
    ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∀ ξ : ℝ, 0 < ξ → ξ < τ/10 →
    ∃ V c : ℝ, 0 < V ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ (δ : ℝ) (J : ℕ), 0 < δ → δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 →
        ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop, ConeBound ν K D L k₀ η τ δ J k V c A ξ

theorem retention (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hK : 8 ≤ K) (hB : Prediction.Shrink ν B)
    (hK' : (↑(B*16:ℕ):ℝ)+1 ≤ K) (hc : ConeEstimate ν K) : Retention ν K := by
  intro D L hD hL
  filter_upwards [eventually_short,eventually_gt_atTop 0] with n hn hn'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with η hη hη'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with τ hτ hτ'
  change 0 < τ at hτ
  let ξ := τ/16
  let ε := ξ^2/4
  have hξ : 0 < ξ := by unfold ξ; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨V,c,hV,hc,hc',hcone⟩ := hc D L hD hL n hn' η hη hη' τ hτ hτ' ξ hξ
    (by unfold ξ; linarith only [hτ])
  obtain ⟨δ,J,u,hδ,hsm,hready⟩ := guards hK hK' hn' hn hc hc' hξ
  obtain ⟨A,hA,hbound⟩ := hcone δ J hδ hsm
  obtain ⟨d,r,U,M,hd,hr,hU,hM,hrate,hfast⟩ := comparisons hν hF hW hη hη' he u
  have hg := growth_dyadicLog (boxSum_pos hν) slidingConstant_pos (fun _ _ => boxSum_scale hν)
  have hfac := factor_pos (le_trans (by norm_num : (0:ℝ) ≤ 8) hK) hδ hM hV hU r u
  have hclose := recurrence_close (boxSum_pos hν) hg (envelope_pos A (Real.logb 2 slidingConstant) hd).le hfac.le hξ
    (show 4*ξ ≤ τ by unfold ξ; linarith only [hτ])
    (show ε < ξ^2 by unfold ε; linarith only [sq_pos_of_pos hξ]) 4
  refine ⟨δ,J,hδ.le,hsm,?_⟩
  filter_upwards [hready,hbound,hclose] with k hk hbk hck
  exact pass hk hν hB hd hr hU.le hV.le hM hrate hg hξ.le hA.le (hfast k) hck hbk

theorem all_long (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hc : ∀ᶠ K : ℝ in atTop, ConeEstimate ν K) :
    ∀ᶠ K : ℝ in atTop, Retention ν K := by
  obtain ⟨B,hB⟩ := Prediction.shrink hν
  filter_upwards [hc,eventually_ge_atTop 8,eventually_ge_atTop ((↑(B*16:ℕ):ℝ)+1)]
    with K h hK hK'
  exact retention hν hF hW hK hB hK' h

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
