module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Threshold
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a box of the size of the scale the balanced potential of a smooth source of
mean zero is close to the potential in every finite order. The two coefficients
are bounded and tend to their limits in the mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ}

theorem box_ratio_le (M : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ((box (M * R)).card : ℝ) / (R:ℝ) ^ 3 ≤ (2 * M + 1) ^ 3 := by
  have hR0 : (1:ℝ) ≤ R := by exact_mod_cast hR
  rw [div_le_iff₀ (by positivity), Pressure.box_card, ← mul_pow]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  linarith

/-- A bounded factor with a small mean times a function with a bounded moment. -/
theorem integral_factor_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : Ω → ℝ} {C : ℝ} {q : ℕ} (hq : 1 ≤ q) (ha : Measurable a) (hb : Measurable b)
    (h1 : ∀ ω, |a ω| ≤ 1) (hi : Integrable (fun ω => |b ω| ^ (2 * q)) μ)
    (hC : ∫ ω, |b ω| ^ (2 * q) ∂μ ≤ C) :
    Integrable (fun ω => |a ω * b ω| ^ q) μ ∧
      ∫ ω, |a ω * b ω| ^ q ∂μ ≤ √(∫ ω, |a ω| ∂μ) * √C := by
  have e2 (f : Ω → ℝ) : (fun ω => (|f ω| ^ q) ^ 2) = fun ω => |f ω| ^ (2 * q) := by
    funext ω
    rw [← pow_mul, mul_comm]
  have ha1 : Integrable (fun ω => |a ω|) μ :=
    Integrable.of_bound ha.abs.aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      exact h1 ω)
  have hle (ω) : |a ω| ^ (2 * q) ≤ |a ω| := by
    refine (pow_le_pow_of_le_one (abs_nonneg _) (h1 ω) (by omega : 1 ≤ 2 * q)).trans_eq (pow_one _)
  have ha2 : Integrable (fun ω => |a ω| ^ (2 * q)) μ :=
    ha1.mono' (ha.abs.pow_const _).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle ω)
  have hma : MemLp (fun ω => |a ω| ^ q) 2 μ :=
    (memLp_two_iff_integrable_sq (ha.abs.pow_const q).aestronglyMeasurable).mpr (by rwa [e2])
  have hmb : MemLp (fun ω => |b ω| ^ q) 2 μ :=
    (memLp_two_iff_integrable_sq (hb.abs.pow_const q).aestronglyMeasurable).mpr (by rwa [e2])
  have he : (fun ω => |a ω * b ω| ^ q) = fun ω => |a ω| ^ q * |b ω| ^ q := by
    funext ω
    rw [abs_mul, mul_pow]
  have h := Compact.integral_mul_le hma hmb
  simp only [abs_mul, abs_pow, abs_abs] at h
  rw [e2, e2] at h
  rw [he]
  refine ⟨hma.integrable_mul hmb, h.trans (mul_le_mul (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_le_sqrt hC) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
  exact integral_mono ha2 ha1 hle

theorem isClose (hβ : 0 ≤ β) (hn : 1 ≤ n) (hm : Compact.Moments β E ν)
    (h1 : Tendsto (fun R : ℕ => ∫ η, |lead β E n c d₀ L R η - 1| ∂(shade E ν).toMeasure) atTop (𝓝 0))
    (h2 : ∀ g : RealTest, Within L g → (∀ x, |g x| ≤ 1) → ∫ x, g x = 0 →
      Tendsto (fun R : ℕ => ∫ η, |offset β E n c d₀ L R (sample R g) η| ∂(shade E ν).toMeasure)
        atTop (𝓝 0)) : IsClose β E ν n c d₀ L := by
  intro g hg hg1 h0 M q hq
  obtain ⟨C, hC, hb⟩ := exists_bulk_moment hβ hm L (2 * q)
  let u (R : ℕ) : ℝ := √(∫ η, |lead β E n c d₀ L R η - 1| ∂(shade E ν).toMeasure)
  let w (R : ℕ) : ℝ := √(∫ η, |offset β E n c d₀ L R (sample R g) η| ∂(shade E ν).toMeasure)
  have hlim : Tendsto (fun R : ℕ => (2 * (M:ℝ) + 1) ^ 3 * (2 ^ (q - 1) * (u R * √C + w R * √C)))
      atTop (𝓝 0) := by
    have hu : Tendsto u atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at h
    have hw : Tendsto w atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp (h2 g hg hg1 h0)
      rwa [Real.sqrt_zero] at h
    have h := (((hu.mul_const √C).add (hw.mul_const √C)).const_mul (2 ^ (q - 1) : ℝ)).const_mul
      ((2 * (M:ℝ) + 1) ^ 3)
    rw [zero_mul, add_zero, mul_zero, mul_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun R => div_nonneg (Finset.sum_nonneg fun x _ => integral_nonneg fun _ => by positivity)
      (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hs1 : ∀ x, |sample R g x| ≤ 1 := fun x => hg1 _
  have hR0 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  have hsite (x : Site) : ∫ η, |balanced β E n c d₀ L R (sample R g) x η -
      bulk β E R (box (L * R)) (sample R g) x η| ^ q ∂(shade E ν).toMeasure ≤
        2 ^ (q - 1) * (u R * √C + w R * √C) := by
    obtain ⟨i1, b1⟩ := hb R hR _ _ (source_box hs1 R) x
    obtain ⟨i2, b2⟩ := hb R hR _ 1 (source_one R) x
    have hlm := measurable_lead hβ E hn c d₀ L R
    have hom := measurable_offset hβ E hn c d₀ L R (sample R g)
    obtain ⟨j1, c1⟩ := integral_factor_le hq (hlm.sub_const 1) (measurable_bulk hβ E R _ _ x)
      (fun η => by
        have hl := lead_mem β E n c d₀ L R η
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hl.2])]
        linarith [hl.1]) i1 b1
    obtain ⟨j2, c2⟩ := integral_factor_le hq hom (measurable_bulk hβ E R _ _ x)
      (abs_offset_le hβ E n c d₀ L R hs1) i2 b2
    refine le_trans (integral_mono_of_nonneg (.of_forall fun η => by positivity)
      ((j1.add j2).const_mul (2 ^ (q - 1) : ℝ)) (.of_forall fun η => ?_)) ?_
    · have e1 : balanced β E n c d₀ L R (sample R g) x η - bulk β E R (box (L * R)) (sample R g) x η =
          (lead β E n c d₀ L R η - 1) * bulk β E R (box (L * R)) (sample R g) x η -
            offset β E n c d₀ L R (sample R g) η * bulk β E R (box (L * R)) 1 x η := by
        rw [balanced]
        ring
      change |(_ : ℝ)| ^ q ≤ (2:ℝ) ^ (q - 1) * (|(_ : ℝ)| ^ q + |(_ : ℝ)| ^ q)
      rw [e1]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) q).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) q)
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (integral_add j1 j2).trans_le (add_le_add c1 c2)
  have hnn : 0 ≤ 2 ^ (q - 1) * (u R * √C + w R * √C) :=
    (integral_nonneg fun _ => by positivity).trans (hsite 0)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hsite x) hR0.le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (box_ratio_le M hR) hnn

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
