module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The joint report of a finer letter and of the coarser letter drawn
from it. Averages of functions of a mixed report under the law of the
mixed sensor are averages under the joint report, after the unused
letters are replaced by private coins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Spin (joint)
open UniqueCFT.Report (Law)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

section
variable {F C : Type} [Fintype F] [Fintype C] {o : Site} {L : ℕ}

/-- The coarser sensor. -/
def coarse (P : Sensor F o L) (K : F → Law C) : Sensor C o L where
  read σ i := (P.read σ i).bind K
  measurable i a := Finset.measurable_sum _ fun b _ => (P.measurable i b).mul_const _
  support i a := by
    intro σ τ h
    exact sum_congr rfl fun b _ => congrArg (· * (K b).mass a) (P.support i b h)

/-- Both letters. -/
def duo (P : Sensor F o L) (K : F → Law C) : Sensor (F × C) o L where
  read σ i :=
    { mass := fun a => (P.read σ i).mass a.1*(K a.1).mass a.2
      positive := fun a => mul_pos ((P.read σ i).positive a.1) ((K a.1).positive a.2)
      total := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum,(K _).total,mul_one]
        exact (P.read σ i).total }
  measurable i a := (P.measurable i a.1).mul_const _
  support i a := by
    intro σ τ h
    exact congrArg (· * (K a.1).mass a.2) (P.support i a.1 h)

end

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] {o : Site} {L N : ℕ}
    {P : Sensor F o L} {K : F → Law C} {S : Set Site}

/-- The probability of replacing the unused letter. -/
def fill (S : Set Site) (i : Site) (z y : F × C) : ℝ :=
  if i ∈ S then (if z.1 = y.1 then (Fintype.card C:ℝ)⁻¹ else 0)
    else if z.2 = y.2 then (Fintype.card F:ℝ)⁻¹ else 0

theorem fill_nonneg (S : Set Site) (i : Site) (z y : F × C) : 0 ≤ fill S i z y := by
  unfold fill
  split_ifs <;> positivity

theorem fill_total (S : Set Site) (i : Site) (z : F × C) : ∑ y, fill S i z y = 1 := by
  have h₁ : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h₂ : (Fintype.card F:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  by_cases h : i ∈ S
  · rw [sum_comm]
    simp [fill,h,h₁]
  · simp [fill,h,h₂]

omit [Nonempty F] [Nonempty C] in
theorem fill_eq {i : Site} {z y : F × C} (h : fill S i z y ≠ 0) :
    (i ∈ S → z.1 = y.1) ∧ (i ∉ S → z.2 = y.2) := by
  unfold fill at h
  constructor <;> intro hi
  · rw [ite_eq_left hi] at h
    by_contra hn
    exact h (ite_eq_right hn)
  · rw [ite_eq_right hi] at h
    by_contra hn
    exact h (ite_eq_right hn)

theorem duo_fill (σ : Ω) (i : Site) (y : F × C) :
    ∑ z, ((duo P K).read σ i).mass z*fill S i z y = ((mix P (coarse P K) S).read σ i).mass y := by
  rw [Fintype.sum_prod_type]
  by_cases h : i ∈ S
  · rw [mix_in h]
    simp only [fill,h,ite_true,duo,mul_ite,mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,ite_true]
    rw [← sum_mul,← mul_sum,(K y.1).total,mul_one]
  · rw [mix_out h]
    simp only [fill,h,ite_false,duo,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rw [← sum_mul,mul_comm]
    rfl

/-- The average of a function of the mixed report over the private coins. -/
def refill (S : Set Site) (Φ : Word (F × C) N → ℝ) (z : Word (F × C) N) : ℝ :=
  ∑ y : Word (F × C) N, (∏ i, fill S i.val (z i) (y i))*Φ y

theorem refill_mean (Φ : Word (F × C) N → ℝ) (σ : Ω) :
    ∑ z, (duo P K).weight z σ*refill S Φ z = ∑ y, (mix P (coarse P K) S).weight y σ*Φ y := by
  simp only [refill,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc,← sum_mul]
  refine congrArg (· * Φ y) ?_
  change ∑ z : Word (F × C) N, (∏ i, ((duo P K).read σ i.val).mass (z i))*(∏ i, fill S i.val (z i) (y i)) =
    ∏ i, ((mix P (coarse P K) S).read σ i.val).mass (y i)
  simp only [← prod_mul_distrib,← duo_fill (P := P) (K := K) (S := S)]
  have hh := prod_univ_sum (fun _ : ↥(box N) => (univ : Finset (F × C))) fun i z =>
    ((duo P K).read σ i.val).mass z*fill S i.val z (y i)
  rw [Fintype.piFinset_univ] at hh
  exact hh.symm

/-- A bound for all words with the same used letters. -/
theorem refill_bound {Φ : Word (F × C) N → ℝ} {z : Word (F × C) N} {a : ℝ}
    (h : ∀ y : Word (F × C) N, (∀ i, (i.val ∈ S → (z i).1 = (y i).1) ∧
      (i.val ∉ S → (z i).2 = (y i).2)) → a ≤ Φ y) : a ≤ refill S Φ z := by
  have ht : ∑ y : Word (F × C) N, ∏ i, fill S i.val (z i) (y i) = 1 := by
    have hh := prod_univ_sum (fun _ : ↥(box N) => (univ : Finset (F × C))) fun i y => fill S i.val (z i) y
    rw [Fintype.piFinset_univ] at hh
    rw [← hh]
    exact prod_eq_one fun i _ => fill_total S i.val (z i)
  calc
    a = ∑ y : Word (F × C) N, (∏ i, fill S i.val (z i) (y i))*a := by rw [← sum_mul,ht,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      by_cases h₀ : ∏ i, fill S i.val (z i) (y i) = 0
      · rw [h₀,zero_mul,zero_mul]
      · have h₁ := prod_ne_zero_iff.mp h₀
        refine mul_le_mul_of_nonneg_left (h y fun i => ?_) (prod_nonneg fun i _ => fill_nonneg ..)
        exact fill_eq (h₁ i (mem_univ i))

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L N : ℕ}
    {ν : ProbabilityMeasure Ω}

/-- Expectations of a word and the spins as sums over words. -/
theorem joint_words (P : Sensor A 0 L) {F : Word A N × Ω → ℝ} {B : ℝ} (hF : Test F B) :
    (∫ q, F ((box N).restrict q.2,q.1) ∂joint (reader P) ν) =
      ∫ σ, ∑ y, P.weight y σ*F (y,σ) ∂ν.toMeasure := by
  have hI := (hF.comp (measurable_reading (A := A) N)).integrable (joint (reader P) ν)
  refine (Measure.integral_compProd hI).trans (integral_congr_ae (.of_forall fun σ => ?_))
  change (∫ w, F ((box N).restrict w,σ) ∂(reader P).given σ) = ∑ y, P.weight y σ*F (y,σ)
  rw [← P.integral_draw σ fun y => F (y,σ),← Reported.given_words P σ N]
  have hs : Measurable fun y : Word A N => F (y,σ) := hF.1.comp measurable_prodMk_right
  exact (integral_map (φ := (box N).restrict (π := fun _ => A)) (f := fun y => F (y,σ))
    (Finset.measurable_restrict _).aemeasurable hs.aestronglyMeasurable).symm

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
