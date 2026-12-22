module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Limit

/-! Choose the long amplitude and the clearance after fixing the cone angle. The number of steps and the lower cutoff on parent sizes may then grow independently. -/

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

theorem clearance (hc : 0 < c) (k₀ : ℕ) :
    ∃ J : ℕ, 1/(k₀:ℝ)^2 * (3/4)^J < c/(32*3100) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul (1/(k₀:ℝ)^2)
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds (by positivity : 0 < c/(32*3100)))).exists

theorem guards (hK : 8 ≤ K) (hB : (↑(B*16:ℕ):ℝ)+1 ≤ K) (hk₀ : 0 < k₀)
    (hsm : 1/(k₀:ℝ)^2 < 1/1000000) (hc : 0 < c) (hc' : c ≤ 1) (hξ : 0 < ξ) :
    ∃ (δ : ℝ) (J u : ℕ), 0 < δ ∧ δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 ∧
      ∀ᶠ k : ℕ in atTop, Guard K δ c k₀ k J B u (delay ξ k) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨u,hu⟩ := (ht.eventually_ge_atTop (16*B/c)).exists
  obtain ⟨m,hm,hm'⟩ := ((ht.eventually_ge_atTop (120/c)).and
    (ht.eventually_ge_atTop (100*(K+6)))).exists
  obtain ⟨J,hJ⟩ := clearance hc k₀
  let δ := min (c/(32*3100)) (1/1000000 - 1/(k₀:ℝ)^2)
  have hd : 0 < δ := lt_min (by positivity) (sub_pos.mpr hsm)
  have hs : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 := le_sub_iff_add_le.mp (min_le_right ..)
  refine ⟨δ,J,u,hd,hs,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_delay hξ m] with n hn hl
  have hh := dyadic_le hl.le
  exact ⟨hK,hB,hs,hd,hk₀,hn,hc,hc',by
    linarith only [hJ,show δ ≤ c/(32*3100) from min_le_left ..],
    (div_le_iff₀' hc).mp (hm.trans hh),hm'.trans hh,(div_le_iff₀' hc).mp hu,
    (Nat.zero_le m).trans_lt hl⟩

theorem eventually_short : ∀ᶠ k₀ : ℕ in atTop, 1/(k₀:ℝ)^2 < 1/1000000 := by
  filter_upwards [eventually_ge_atTop 1001] with k hk
  have hp : (1001:ℝ) ≤ k := by exact_mod_cast hk
  apply one_div_lt_one_div_of_lt (by norm_num)
  nlinarith only [hp]

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
