module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Entropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Binary readings with a small conditional mean: their exponential moments and the linear
readings of the joint law. See research/critical-state/work/moderate.md, section 三,
item 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

theorem exp_two_point {s v : ℝ} (hs : s * s = 1) :
    Real.exp (v * s) = Real.cosh v + s * Real.sinh v := by
  rcases mul_self_eq_one_iff.mp hs with rfl | rfl
  · rw [mul_one, one_mul, Real.cosh_add_sinh]
  · rw [mul_neg_one, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- A two-point variable with mean `m` is subgaussian. -/
theorem two_point_le {m : ℝ} (hm : |m| ≤ 1) (v : ℝ) :
    Real.cosh v + m * Real.sinh v ≤ Real.exp (v * m + v ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hm
  have hc := convexOn_exp.2 (Set.mem_univ v) (Set.mem_univ (-v))
    (show (0 : ℝ) ≤ (1 - m) / 2 by linarith) (show (0 : ℝ) ≤ (1 + m) / 2 by linarith) (by ring)
  have h3 : (1 - m) / 2 * v + (1 + m) / 2 * -v = -(v * m) := by ring
  simp only [smul_eq_mul, h3] at hc
  have h4 : (1 - m) / 2 * Real.exp v + (1 + m) / 2 * Real.exp (-v) =
      Real.cosh v - m * Real.sinh v := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [h4] at hc
  have h5 : 0 ≤ Real.cosh v + m * Real.sinh v := by
    have h := abs_le.mp ((abs_mul m (Real.sinh v)).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) hm))
    have h' : |Real.sinh v| ≤ Real.cosh v := abs_le.mpr
      ⟨by linarith [Real.cosh_add_sinh v, Real.exp_pos v], by linarith [Real.sinh_lt_cosh v]⟩
    linarith [h.1]
  have h6 : (Real.cosh v + m * Real.sinh v) * (Real.cosh v - m * Real.sinh v) ≤
      Real.exp (v ^ 2) := by
    have h7 : Real.cosh v ^ 2 ≤ Real.exp (v ^ 2) := by
      refine (pow_le_pow_left₀ (Real.cosh_pos v).le (Real.cosh_le_exp_half_sq v) 2).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    nlinarith [sq_nonneg (m * Real.sinh v)]
  have h8 := (mul_le_mul_of_nonneg_left hc h5).trans h6
  have h9 := mul_le_mul_of_nonneg_right h8 (Real.exp_pos (v * m)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at h9
  rwa [add_comm (v * m)]

variable {Ω A κ : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [SecondCountableTopology Ω] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ] [DecidableEq κ]

variable {ρ : Measure A} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : κ → A → Ω → ℝ} {J J₀ S : Finset κ} {i : κ} {s : A → ℝ} {m : κ → Ω → ℝ}

/-- A fair sign as a function of the outcome. -/
structure Fair (ρ : Measure A) (s : A → ℝ) : Prop where
  continuous : Continuous s
  square : ∀ a, s a * s a = 1
  mean : ∫ a, s a ∂ρ = 0

omit [T2Space A] [SecondCountableTopology A] in
theorem Fair.integral_exp (hs : Fair ρ s) (t v : ℝ) :
    ∫ a, (1 + s a * t) * Real.exp (v * s a) ∂ρ = Real.cosh v + t * Real.sinh v := by
  have h (a : A) : (1 + s a * t) * Real.exp (v * s a) =
      (Real.cosh v + t * Real.sinh v) + (Real.sinh v + t * Real.cosh v) * s a := by
    rw [exp_two_point (hs.square a)]
    linear_combination t * Real.sinh v * hs.square a
  simp only [h]
  rw [integral_add (integrable_const _) ((integrable_continuous hs.continuous).const_mul _),
    integral_const_mul, hs.mean]
  simp

omit [T2Space A] [SecondCountableTopology A] in
theorem Fair.integral_affine (hs : Fair ρ s) (t v : ℝ) :
    ∫ a, s a * (t + s a * v) ∂ρ = v := by
  have h (a : A) : s a * (t + s a * v) = v + t * s a := by
    linear_combination v * hs.square a
  simp only [h]
  rw [integral_add (integrable_const _) ((integrable_continuous hs.continuous).const_mul _),
    integral_const_mul, hs.mean]
  simp

variable (hf : Kernel ρ f)
include hf

/-- The exponential moment of the binary readings under their own law. -/
theorem Kernel.probe_exp_le (hs : Fair ρ s) (hb : ∀ i ∈ J₀, ∀ a ω, f i a ω = 1 + s a * m i ω)
    (hm : ∀ i ∈ J₀, ∀ ω, |m i ω| ≤ 1) (hc : ∀ i, Continuous (m i)) (v : κ → ℝ) :
    ∫ y, evidence μ f J₀ y * Real.exp (∑ i ∈ J₀, v i * s (y i)) ∂(Measure.pi fun _ => ρ) ≤
      Real.exp (∑ i ∈ J₀, v i ^ 2) * ∫ ω, Real.exp (∑ i ∈ J₀, v i * m i ω) ∂μ := by
  have hΦ : Continuous fun y : κ → A => Real.exp (∑ i ∈ J₀, v i * s (y i)) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (hs.continuous.comp (continuous_apply i))).rexp
  have h1 := hf.integral_moment (μ := μ) (J := J₀) hΦ (continuous_const (y := (1 : ℝ)))
  have h2 (ω : Ω) : ∫ y, Real.exp (∑ i ∈ J₀, v i * s (y i)) * joint f J₀ y ω
      ∂(Measure.pi fun _ => ρ) = ∏ i ∈ J₀, (Real.cosh (v i) + m i ω * Real.sinh (v i)) := by
    have h3 := integral_table (ρ := ρ) J₀ fun i a => f i a ω * Real.exp (v i * s a)
    have h4 (y : κ → A) : Real.exp (∑ i ∈ J₀, v i * s (y i)) * joint f J₀ y ω =
        ∏ i ∈ J₀, f i (y i) ω * Real.exp (v i * s (y i)) := by
      rw [Real.exp_sum, joint, Finset.prod_mul_distrib, mul_comm]
    simp only [h4]
    refine h3.trans (Finset.prod_congr rfl fun i hi => ?_)
    simp only [hb i hi]
    exact hs.integral_exp _ _
  have h5 (y : κ → A) : evidence μ f J₀ y * Real.exp (∑ i ∈ J₀, v i * s (y i)) =
      Real.exp (∑ i ∈ J₀, v i * s (y i)) * moment μ f J₀ (fun _ => 1) y := mul_comm _ _
  simp only [h5]
  rw [h1, ← integral_const_mul]
  simp only [h2, one_mul]
  refine integral_mono (integrable_continuous (continuous_finsetProd _ fun i _ =>
    continuous_const.add ((hc i).mul continuous_const))) (integrable_continuous
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (hc i)).rexp)) fun ω => ?_
  simp only
  rw [← Real.exp_add, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
  · have h := abs_le.mp ((abs_mul (m i ω) (Real.sinh (v i))).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (hm i hi ω)))
    have h' : |Real.sinh (v i)| ≤ Real.cosh (v i) := abs_le.mpr
      ⟨by linarith [Real.cosh_add_sinh (v i), Real.exp_pos (v i)],
        by linarith [Real.sinh_lt_cosh (v i)]⟩
    linarith [h.1]
  · rw [add_comm (v i ^ 2)]
    exact two_point_le (hm i hi ω) (v i)

/-- A linear reading of one binary outcome sees the posterior mean without it. -/
theorem Kernel.integral_sign (hs : Fair ρ s) (hi : i ∉ S) (hJ : insert i S ⊆ J)
    (hb : ∀ a ω, f i a ω = 1 + s a * m i ω) (hc : Continuous (m i)) {v : (κ → A) → ℝ}
    (hv : Continuous v) (hl : Local S v) :
    ∫ x, v x * s (x i) * evidence μ f J x ∂(Measure.pi fun _ => ρ) =
      ∫ x, v x * moment μ f S (m i) x ∂(Measure.pi fun _ => ρ) := by
  have hsi : Continuous fun x : κ → A => s (x i) := hs.continuous.comp (continuous_apply i)
  have h1 := hf.integral_marginal (μ := μ) (Φ := fun x => v x * s (x i)) hJ (hv.mul hsi)
    (fun x y h => congrArg₂ (· * ·) (hl x y fun j hj => h j (Finset.mem_insert_of_mem hj))
      (congrArg s (h i (Finset.mem_insert_self i S)))) (continuous_const (y := (1 : ℝ)))
  refine h1.trans ?_
  have h2 (x : κ → A) (a : A) : moment μ f S (f i a) x =
      evidence μ f S x + s a * moment μ f S (m i) x := by
    have h3 (ω : Ω) : f i a ω * joint f S x ω =
        1 * joint f S x ω + s a * (m i ω * joint f S x ω) := by
      rw [hb]
      ring
    simp only [moment, h3, evidence]
    rw [integral_add (hf.integrable_section continuous_const x)
      ((hf.integrable_section hc x).const_mul _), integral_const_mul (s a)]
  have h4 (x : κ → A) : v x * s (x i) * moment μ f (insert i S) (fun _ => 1) x =
      v x * (s (x i) * (evidence μ f S x + s (x i) * moment μ f S (m i) x)) := by
    have h5 := hf.evidence_insert (μ := μ) hi x
    rw [hf.evidence_mul_post, h2] at h5
    rw [← h5, evidence]
    ring
  simp only [h4]
  have hE := hf.evidence_continuous (μ := μ) (J := S)
  have hM := hf.moment_continuous (μ := μ) (J := S) hc
  have h6 := integral_fresh (ρ := ρ) hi
    (Θ := fun x a => v x * (s a * (evidence μ f S x + s a * moment μ f S (m i) x)))
    ((hv.comp continuous_fst).mul ((hs.continuous.comp continuous_snd).mul
      ((hE.comp continuous_fst).add ((hs.continuous.comp continuous_snd).mul
        (hM.comp continuous_fst))))) fun a x y h => by
          have e1 : evidence μ f S x = evidence μ f S y := local_moment x y h
          have e2 : moment μ f S (m i) x = moment μ f S (m i) y := local_moment x y h
          simp only [hl x y h, e1, e2]
  refine h6.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [integral_const_mul, hs.integral_affine]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
