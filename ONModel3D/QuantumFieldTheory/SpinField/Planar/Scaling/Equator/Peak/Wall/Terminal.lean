module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Outer

/-! # Measuring all three regimes at the unit mirror

The amplitude can be the envelope, the peak, or the sample size with
both endpoint errors. The comparison constant only depends on the
error allowance and the original table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error)
open Set MeasureTheory
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β ν r K A ε : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}

private theorem geometry (hr : r ∈ Ioc (0:ℝ) (1/4)) :
    ∃ j : ℕ, ∀ᶠ t in atTop,
      8 * initial (r/16) t < initial r t ∧ initial r t ≤ terminal t ∧
      terminal t ≤ initial r t + 2 ^ j * initial r t := by
  have hr₀ := hr.1
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2/r) one_lt_two
  refine ⟨j,?_⟩
  filter_upwards [(tendsto_initial hr₀).eventually_gt_atTop 1,
    tendsto_terminal.eventually_gt_atTop 0] with t ht ht'
  let n := terminal t
  let m := initial r t
  have hm : 1 < (m:ℝ) := by exact_mod_cast ht
  have h₁ : r * (n:ℝ) < m + 1 := Nat.lt_floor_add_one _
  have h₂ : 2 * (n:ℝ) < 2^j * (r * n) := by
    rw [← mul_assoc]
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr ht'
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hr₀).mp hj) hn
  refine ⟨?_,Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (hr.2.trans (by norm_num))),?_⟩
  · have hb := Nat.floor_le (show 0 ≤ r/16 * (n:ℝ) by positivity)
    change (8:ℕ) * ⌊r/16 * (n:ℝ)⌋₊ < m
    exact_mod_cast (show (8:ℝ) * ⌊r/16 * (n:ℝ)⌋₊ < m by linarith only [hm,h₁,hb])
  · have hq : (n:ℝ) ≤ m + (2:ℝ)^j * m := by
      linarith only [hm,h₂,mul_lt_mul_of_pos_left h₁ (pow_pos (by norm_num : (0:ℝ)<2) j),
        mul_lt_mul_of_pos_left hm (pow_pos (by norm_num : (0:ℝ)<2) j)]
    exact_mod_cast hq

/-- One physical reading controls the true tensor signal up to an
arbitrarily small fraction of the amplitude. The comparison constant
is chosen before the rate, the time and the amplitude. -/
theorem Table.terminal_control (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist)
    (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ β : ℝ, 0 < β → β < ξ → ∀ᶠ t in atTop, ∀ (ν a : ℝ),
      0 < ν → ν ≤ 1 → exponential (signal V) t₀ ν t ≤ 2 * a → error β t ≤ a →
      signal V t ≤ ε * a + C * Shell.mirror μ (T.X t) (terminal t) := by
  obtain ⟨D⟩ := exists_transfer (Shell.detects hμ hc) hc
  let r := radius D T ε
  have hr : r ∈ Ioc (0:ℝ) (1/4) := radius_mem D T hε
  have hr₀ := hr.1
  have hr' : r / 16 ∈ Ioc (0:ℝ) (1/4) :=
    ⟨by positivity, (div_le_self hr₀.le (by norm_num)).trans hr.2⟩
  obtain ⟨j,hg⟩ := geometry hr
  obtain ⟨B,hB,hwall⟩ := WallGate.heatedPinning hc
  let M := B * 3 / (r/16)^5
  have hM : 0 < M := by unfold M; positivity
  have hA := T.pos
  have hD := D.pos
  let δ := ε / (2 * (T.A * D.D))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,ho⟩ := outer hμ hM hδ j
  refine ⟨T.A * D.D * C,by positivity,?_⟩
  intro β hβ hβξ
  filter_upwards [h.single hμ D hβ hβξ hr,hg,T.bounded,T.localize r hr₀,
    T.localize _ hr'.1,(tendsto_initial hr'.1).eventually_gt_atTop 0,
    peak_price h.alpha h.kappa hβ hβξ h.unit h.room h.compare h.bounded h.cap hr'.1 hr'.2]
    with t ht hu hb hx hy hi hw ν a hν hν₁ hp he
  have ha := (Speed.error_pos _ _).trans_le he
  have hw' : Shell.mirror μ (T.X t) (initial r t) ≤ M * a := by
    refine (Shell.mirror_le_prediction_bounded hμ hi hB
      (hwall betaChi Threshold.betaChi_pos.le le_rfl _ hi).1 hb hy hu.1).trans ?_
    obtain ⟨i,hi⟩ := h.component t
    rw [hi]
    exact (mul_le_mul_of_nonneg_left (hw _ le_rfl (by omega) ν a hν hν₁ hp he i)
      hB.le).trans_eq (by unfold M; ring)
  have h₁ := ho hb hx hu.2.1 hu.2.2 ha hw'
  have h₂ : Wall.factor D T * r ^ 3 ≤ ε / 4 := by
    have hF := factor_pos D T
    have hr₁ : r ≤ 1 := hr.2.trans (by norm_num)
    have hle : r ≤ ε / (4 * Wall.factor D T) := min_le_right ..
    rw [le_div_iff₀ (by positivity)] at hle
    linarith only [hle,mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hr₀.le hr₁ (show (3:ℕ) ≠ 0 by decide)) hF.le]
  have hd : T.A * D.D * δ = ε / 2 := by unfold δ; field_simp
  linarith only [ht ν a hν hν₁ hp he,mul_le_mul_of_nonneg_left h₁ (mul_pos hA hD).le,
    mul_le_mul_of_nonneg_right h₂ ha.le,congrArg (· * a) hd,mul_pos hε ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
