module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Bad
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Locate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Power
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Result

/-! Without a power saving, every tilt below three admits arbitrarily
late indices with little accumulated loss. Moving back to a record
costs at most a factor of ten. Letting the tilts increase to three
then gives a common sequence for all fixed tilts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian NonGaussian.Budget
open NonGaussian.Threshold (boxSum_pos)
open StatisticalMechanics.PhaseDiagram.Decay.Planar (boundary_power)
open scoped Topology

variable {ν : State}

private theorem upper (hν : IsFreeBoundaryState betaChi ν) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n : ℕ in atTop, mass ν n ≤ (2-θ) * n := by
  obtain ⟨ε, he, C, hc, _, h⟩ := boundary_power hν
  refine ⟨ε/2, half_pos he, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Real.logb 2 C / (ε/2)))] with n hn
  have hb : boxSum ν (2^n) ≤ C * ((2 : ℝ)^n)^(2-ε) := by
    simpa only [Threshold.boxSum_eq, Nat.cast_pow, Nat.cast_two] using h (2^n) (by positivity)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (boxSum_pos hν _) hb
  rw [Real.logb_mul hc.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), logb_two_pow] at hl
  unfold mass dyadicLog
  linarith only [hl, (div_le_iff₀ (half_pos he)).mp hn]

private theorem saved_zero (ν : State) (ρ : ℝ) :
    saved ν ρ 0 = density ν 0 - charge ν 0 := by
  obtain ⟨i, hi, he⟩ := peak_at (loss ν ρ) 0
  rw [Nat.eq_zero_of_le_zero hi] at he
  rw [saved, he, loss, smooth_record (record_zero _ _), smooth_record (record_zero _ _)]

private theorem late {v : ℕ → ℝ} (hm : Monotone v) (hg : ¬ HasGain v)
    {δ : ℝ} (hd : 0 < δ) (N : ℕ) : ∃ j ≥ N, v j - v 0 ≤ δ * j := by
  by_contra! h
  refine hg ⟨δ, δ * N - v 0, hd, fun j => ?_⟩
  rcases le_total j N with hj | hj
  · linarith only [hm (Nat.zero_le j),
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ N) hd.le]
  · linarith only [h j hj, mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) N)]

private theorem endpoint (hν : IsFreeBoundaryState betaChi ν) (h : ¬ PowerBound ν)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    ∃ i ≥ n, IsRecord (mass ν) (5/6) i ∧
      saved ν (3-δ) i - saved ν (3-δ) 0 ≤ 10 * δ * i := by
  have hg : ¬ HasGain (saved ν (3-δ)) :=
    fun hv => h (power_of_gain hν (by linarith only [hd']) (by linarith only [hd]) hv)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((locate hν).and (eventually_ge_atTop (10*n)))
  have hm : Monotone (saved ν (3-δ)) := peak_mono _
  obtain ⟨j,hj,hv⟩ := late hm hg hd N
  obtain ⟨⟨i,hij,hi,he⟩,hn⟩ := hN j hj
  refine ⟨i, ?_, hi.of_le (by norm_num), ?_⟩
  · have ht : (10:ℝ) * n ≤ j := by exact_mod_cast hn
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [ht,he])
  · refine ((sub_le_sub (hm hij) le_rfl).trans hv).trans ?_
    rw [mul_comm 10, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) hd.le

theorem «prefix» (hν : IsFreeBoundaryState betaChi ν) (h : ¬ PowerBound ν) :
    ∃ a, Prefix ν a := by
  let d (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hd' (n : ℕ) : d n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  choose a ha ha' hv using fun n => endpoint hν h (hd n) (hd' n) n
  have hg : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  obtain ⟨θ,hθ,hu⟩ := upper hν
  refine ⟨a, hg, ha', ⟨θ, hθ, hg.eventually hu⟩, ?_⟩
  intro ρ τ _ hr hτ ε he
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr hr),
    ht.eventually_lt_const (by positivity : 0 < τ*ε/10)] with n hρ hn
  have h₁ := expensive (v := saved ν ρ) (peak_mono _) hτ (a n)
  have h₂ := saved_mono_exponent ν (show ρ ≤ 3-d n by linarith only [hρ]) (a n)
  have h₃ := hv n
  rw [saved_zero] at h₁ h₃
  apply le_of_mul_le_mul_left _ hτ
  rw [← mul_assoc]
  exact ((h₁.trans (sub_le_sub h₂ le_rfl)).trans h₃).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hn]) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
