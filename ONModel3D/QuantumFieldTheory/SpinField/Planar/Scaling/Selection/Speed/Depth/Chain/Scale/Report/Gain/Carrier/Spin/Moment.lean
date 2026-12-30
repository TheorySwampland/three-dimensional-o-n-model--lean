module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moments of a sum of nonnegative variables whose mixed moments are
dominated by products. Only the diagonal part of a high moment is paid
with the high moment of one variable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ] {g : X → ℝ} {B : ℝ}

private theorem power_integrable (hg : Measurable g) (h₀ : ∀ x, 0 ≤ g x) (hB : ∀ x, g x ≤ B) (n : ℕ) :
    Integrable (fun x => g x^n) ρ :=
  (integrable_const (B^n)).mono' (hg.pow_const n).aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (pow_nonneg (h₀ x) n)]
    exact pow_le_pow_left₀ (h₀ x) (hB x) n)

/-- A mixed product of two moments is paid by the extreme ones. -/
private theorem middle (hg : Measurable g) (h₀ : ∀ x, 0 ≤ g x) (hB : ∀ x, g x ≤ B) {N : ℝ}
    (hN : 0 ≤ N) {w : ℕ} (hw : 1 ≤ w) :
    N*(∫ x, g x ∂ρ)*(N*∫ x, g x^w ∂ρ) ≤ N*(∫ x, g x^(w+1) ∂ρ)+(N*∫ x, g x ∂ρ)^(w+1) := by
  let a := N*∫ x, g x ∂ρ
  have ha : 0 ≤ a := mul_nonneg hN (integral_nonneg h₀)
  have hA : 0 ≤ ∫ x, g x^(w+1) ∂ρ := integral_nonneg fun x => pow_nonneg (h₀ x) _
  rcases ha.eq_or_lt with h | h
  · change a*_ ≤ N*_+a^(w+1)
    rw [← h,zero_mul,zero_pow (by omega),add_zero]
    positivity
  have hpoint (x : X) : g x^w ≤ a^(w-1)*g x+a⁻¹*g x^(w+1) := by
    have hx := h₀ x
    rcases le_total (g x) a with h' | h'
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      calc
        _ = g x^(w-1)*g x := (pow_sub_one_mul (by omega) _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h' _) hx
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [pow_succ,inv_mul_eq_div,le_div_iff₀ h]
      exact mul_le_mul_of_nonneg_left h' (by positivity)
  have h₁ : ∫ x, g x^w ∂ρ ≤ a^(w-1)*(∫ x, g x ∂ρ)+a⁻¹*∫ x, g x^(w+1) ∂ρ := by
    have hi := power_integrable (ρ := ρ) hg h₀ hB
    have hi₁ : Integrable g ρ := by simpa only [pow_one] using hi 1
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (hi₁.const_mul _) ((hi _).const_mul _)]
    exact integral_mono (hi w) ((hi₁.const_mul _).add ((hi _).const_mul _)) hpoint
  calc
    _ = a*(N*∫ x, g x^w ∂ρ) := rfl
    _ ≤ a*(N*(a^(w-1)*(∫ x, g x ∂ρ)+a⁻¹*∫ x, g x^(w+1) ∂ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hN) h.le
    _ = a^(w-1)*a*a+(a*a⁻¹)*(N*∫ x, g x^(w+1) ∂ρ) := by unfold a; ring
    _ = _ := by
      rw [mul_inv_cancel₀ h.ne',one_mul,pow_sub_one_mul (by omega),← pow_succ,add_comm]

variable {ι : Type*} [Fintype ι]

private theorem independent_step (hg : Measurable g) (h₀ : ∀ x, 0 ≤ g x) (hB : ∀ x, g x ≤ B)
    (w : ℕ) (i : ι) :
    ∫ x : ι → X, g (x i)*(∑ j, g (x j))^w ∂(Measure.pi fun _ => ρ) ≤
      2^w*((∫ x, g x^(w+1) ∂ρ)+
        (∫ x, g x ∂ρ)*∫ x : ι → X, (∑ j, g (x j))^w ∂(Measure.pi fun _ => ρ)) := by
  let π : Measure (ι → X) := Measure.pi fun _ => ρ
  let R (x : ι → X) := ∑ j ∈ univ.erase i, g (x j)
  have hm (j : ι) : Measurable fun x : ι → X => g (x j) := hg.comp (measurable_pi_apply j)
  have hR : Measurable R := measurable_sum _ fun j _ => hm j
  have hB' (x : X) : 0 ≤ B := (h₀ x).trans (hB x)
  have hR₀ (x : ι → X) : 0 ≤ R x := sum_nonneg fun j _ => h₀ _
  have hR₁ (x : ι → X) : R x ≤ ∑ j, g (x j) :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => h₀ _
  have hbound (x : ι → X) : ∑ j, g (x j) ≤ Fintype.card ι*B := by
    refine (sum_le_card_nsmul _ _ B fun j _ => hB _).trans_eq ?_
    rw [nsmul_eq_mul,card_univ]
  have hiS (n : ℕ) : Integrable (fun x : ι → X => (∑ j, g (x j))^n) π :=
    power_integrable (measurable_sum _ fun j _ => hm j) (fun x => sum_nonneg fun j _ => h₀ _) hbound n
  have hiR (n : ℕ) : Integrable (fun x : ι → X => R x^n) π :=
    power_integrable hR hR₀ (fun x => (hR₁ x).trans (hbound x)) n
  have hiG (n : ℕ) : Integrable (fun x : ι → X => g (x i)^n) π :=
    power_integrable (hm i) (fun x => h₀ _) (fun x => hB _) n
  have hind : IndepFun (fun x : ι → X => g (x i)) (fun x => R x^w) π := by
    have hh : iIndepFun (fun (j : ι) (x : ι → X) => g (x j)) π :=
      iIndepFun_pi (X := fun _ => g) fun _ => hg.aemeasurable
    have := (hh.indepFun_finsetSum_of_notMem (fun j => (hm j)) (notMem_erase i univ)).symm
    have he : (∑ j ∈ univ.erase i, fun x : ι → X => g (x j)) = R := by
      funext x
      exact Finset.sum_apply _ _ _
    rw [he] at this
    exact this.comp measurable_id (measurable_id.pow_const w)
  have hprod : ∫ x, g (x i)*R x^w ∂π = (∫ x, g x ∂ρ)*∫ x, R x^w ∂π := by
    rw [hind.integral_fun_mul_eq_mul_integral (hm i).aestronglyMeasurable
      (hR.pow_const w).aestronglyMeasurable]
    exact congrArg (· * _) (integral_comp_eval (μ := fun _ : ι => ρ) (i := i)
      (f := g) hg.aestronglyMeasurable)
  have hone : ∫ x, g (x i)^(w+1) ∂π = ∫ x, g x^(w+1) ∂ρ :=
    integral_comp_eval (μ := fun _ : ι => ρ) (i := i) (f := fun x => g x^(w+1))
      (hg.pow_const _).aestronglyMeasurable
  have hiP : Integrable (fun x : ι → X => g (x i)*R x^w) π := by
    simpa only [Pi.mul_def] using hind.integrable_mul
      (by simpa only [pow_one] using hiG 1) (hiR w)
  have hpoint (x : ι → X) : g (x i)*(∑ j, g (x j))^w ≤ 2^w*(g (x i)^(w+1)+g (x i)*R x^w) := by
    have hs : ∑ j, g (x j) = g (x i)+R x := (add_sum_erase _ _ (mem_univ i)).symm
    have hp : (g (x i)+R x)^w ≤ 2^w*(g (x i)^w+R x^w) := by
      refine (add_pow_le (h₀ _) (hR₀ x) w).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Nat.sub_le w 1)) ?_)
      have := h₀ (x i)
      have := hR₀ x
      positivity
    rw [hs]
    refine (mul_le_mul_of_nonneg_left hp (h₀ _)).trans_eq ?_
    ring
  refine (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (h₀ _)
    (pow_nonneg (sum_nonneg fun j _ => h₀ _) _)) (((hiG _).add hiP).const_mul _)
    (.of_forall hpoint)).trans ?_
  rw [integral_const_mul,integral_add' (hiG _) hiP,hprod,hone]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_mono (hiR w) (hiS w) fun x => pow_le_pow_left₀ (hR₀ x) (hR₁ x) w)
    (integral_nonneg h₀))) (by positivity)

/-- Independent copies. The constant depends on the order only. -/
theorem independent_moment (w : ℕ) : ∃ C ≥ (1:ℝ), ∀ {X : Type} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {g : X → ℝ} {B : ℝ}, Measurable g → (∀ x, 0 ≤ g x) →
    (∀ x, g x ≤ B) → ∀ {ι : Type} [Fintype ι],
      ∫ x : ι → X, (∑ j, g (x j))^(w+1) ∂(Measure.pi fun _ => ρ) ≤
        C*(Fintype.card ι*(∫ x, g x^(w+1) ∂ρ)+(Fintype.card ι*∫ x, g x ∂ρ)^(w+1)) := by
  induction w with
  | zero =>
    refine ⟨1,le_rfl,fun {X} _ {ρ} _ {g B} hg h₀ hB {ι} _ => ?_⟩
    simp only [zero_add,pow_one,one_mul]
    have hi : Integrable g ρ := by simpa only [pow_one] using power_integrable (ρ := ρ) hg h₀ hB 1
    rw [integral_finsetSum _ fun j _ => (integrable_comp_eval (μ := fun _ : ι => ρ) (i := j) hi)]
    have (j : ι) : ∫ x : ι → X, g (x j) ∂(Measure.pi fun _ => ρ) = ∫ x, g x ∂ρ :=
      integral_comp_eval (μ := fun _ : ι => ρ) (i := j) hg.aestronglyMeasurable
    simp only [this,sum_const,card_univ,nsmul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg h₀))
  | succ w ih =>
    obtain ⟨C,hC,ih⟩ := ih
    refine ⟨2^(w+1)*(1+2*C),by nlinarith [one_le_pow₀ (n := w+1) (one_le_two (α := ℝ))],?_⟩
    intro X _ ρ _ g B hg h₀ hB ι _
    let N : ℝ := Fintype.card ι
    let A := ∫ x, g x^(w+1+1) ∂ρ
    let a := ∫ x, g x ∂ρ
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hA : 0 ≤ A := integral_nonneg fun x => pow_nonneg (h₀ x) _
    have ha : 0 ≤ a := integral_nonneg h₀
    have hm (j : ι) : Measurable fun x : ι → X => g (x j) := hg.comp (measurable_pi_apply j)
    have hi (i : ι) : Integrable (fun x : ι → X => g (x i)*(∑ j, g (x j))^(w+1))
        (Measure.pi fun _ => ρ) := by
      refine (integrable_const (|B| * (Fintype.card ι*|B|)^(w+1))).mono'
        ((hm i).mul ((measurable_sum _ fun j _ => hm j).pow_const _)).aestronglyMeasurable
        (.of_forall fun x => ?_)
      have hs : 0 ≤ ∑ j, g (x j) := sum_nonneg fun j _ => h₀ _
      rw [Real.norm_of_nonneg (mul_nonneg (h₀ _) (pow_nonneg hs _))]
      refine mul_le_mul ((hB _).trans (le_abs_self _)) (pow_le_pow_left₀ hs ?_ _)
        (pow_nonneg hs _) (abs_nonneg _)
      refine (sum_le_card_nsmul _ _ |B| fun j _ => (hB _).trans (le_abs_self _)).trans_eq ?_
      rw [nsmul_eq_mul,card_univ]
    have he : (fun x : ι → X => (∑ j, g (x j))^(w+1+1)) =
        fun x => ∑ i, g (x i)*(∑ j, g (x j))^(w+1) := by
      funext x
      rw [← sum_mul,← pow_succ']
    rw [he,integral_finsetSum _ fun i _ => hi i]
    refine (sum_le_sum fun i _ => independent_step (ρ := ρ) hg h₀ hB (w+1) i).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    have hmid := middle (ρ := ρ) hg h₀ hB hN (w := w+1) (by omega)
    have h₁ := mul_le_mul_of_nonneg_left (ih (ρ := ρ) hg h₀ hB (ι := ι)) (mul_nonneg hN ha)
    have h₂ : N*a*(N*a)^(w+1) = (N*a)^(w+1+1) := (pow_succ' _ _).symm
    have h₃ : N*(a*∫ x : ι → X, (∑ j, g (x j))^(w+1) ∂(Measure.pi fun _ => ρ)) ≤
        2*C*(N*A+(N*a)^(w+1+1)) := by
      have h₄ : 0 ≤ N*A := mul_nonneg hN hA
      calc
        _ = N*a*∫ x : ι → X, (∑ j, g (x j))^(w+1) ∂(Measure.pi fun _ => ρ) := by ring
        _ ≤ _ := h₁
        _ = C*(N*a*(N*∫ x, g x^(w+1) ∂ρ)+N*a*(N*a)^(w+1)) := by unfold N a; ring
        _ ≤ C*((N*A+(N*a)^(w+1+1))+(N*A+(N*a)^(w+1+1))) := by
          rw [h₂]
          exact mul_le_mul_of_nonneg_left (add_le_add hmid (le_add_of_nonneg_left h₄))
            (zero_le_one.trans hC)
        _ = _ := by ring
    have h₅ : 0 ≤ (N*a)^(w+1+1) := by positivity
    calc
      _ = 2^(w+1)*(N*A+N*(a*∫ x : ι → X, (∑ j, g (x j))^(w+1) ∂(Measure.pi fun _ => ρ))) := by
        unfold N A a; ring
      _ ≤ 2^(w+1)*((N*A+(N*a)^(w+1+1))+2*C*(N*A+(N*a)^(w+1+1))) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right h₅) h₃) (by positivity)
      _ = _ := by unfold N A a; ring

/-- Mixed moments below those of independent copies give the same bound
for the sum. -/
theorem dominated_moment (w : ℕ) : ∃ C ≥ (1:ℝ), ∀ {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : X → ℝ}
    {B H : ℝ} {ι : Type} [Fintype ι] {f : ι → Ω → ℝ}, Measurable g → (∀ x, 0 ≤ g x) →
    (∀ x, g x ≤ B) → (∀ i, Measurable (f i)) → (∀ i ω, 0 ≤ f i ω) → (∀ i ω, f i ω ≤ B) → 0 ≤ H →
    (∀ k : ι → ℕ, ∫ ω, ∏ i, f i ω^k i ∂μ ≤ H^(∑ i, k i)*∏ i, ∫ x, g x^k i ∂ρ) →
      ∫ ω, (∑ i, f i ω)^(w+1) ∂μ ≤ C*H^(w+1)*
        (Fintype.card ι*(∫ x, g x^(w+1) ∂ρ)+(Fintype.card ι*∫ x, g x ∂ρ)^(w+1)) := by
  obtain ⟨C,hC,hmoment⟩ := independent_moment w
  refine ⟨C,hC,?_⟩
  intro X Ω _ _ ρ _ μ _ g B H ι _ f hg h₀ hB hf hf₀ hfB hH hdom
  have hprod {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
      {h : ι → Y → ℝ} (hm : ∀ i, Measurable (h i)) (hh : ∀ i y, 0 ≤ h i y) (hb : ∀ i y, h i y ≤ B)
      (k : ι → ℕ) : Integrable (fun y => ∏ i, h i y^k i) ν := by
    refine (integrable_const (∏ i, B^k i)).mono' (measurable_prod _ fun i _ =>
      (hm i).pow_const _).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (prod_nonneg fun i _ => pow_nonneg (hh i y) _)]
    exact prod_le_prod₀ (fun i _ => pow_nonneg (hh i y) _)
      fun i _ => pow_le_pow_left₀ (hh i y) (hb i y) _
  have hexpand {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
      {h : ι → Y → ℝ} (hm : ∀ i, Measurable (h i)) (hh : ∀ i y, 0 ≤ h i y) (hb : ∀ i y, h i y ≤ B) :
      ∫ y, (∑ i, h i y)^(w+1) ∂ν = ∑ k ∈ piAntidiag univ (w+1),
        (Nat.multinomial univ k:ℝ)*∫ y, ∏ i, h i y^k i ∂ν := by
    simp only [sum_pow_eq_sum_piAntidiag]
    rw [integral_finsetSum _ fun k _ => (hprod hm hh hb k).const_mul _]
    exact sum_congr rfl fun k _ => integral_const_mul _ _
  have h₁ : ∫ ω, (∑ i, f i ω)^(w+1) ∂μ ≤
      H^(w+1)*∫ x : ι → X, (∑ j, g (x j))^(w+1) ∂(Measure.pi fun _ => ρ) := by
    rw [hexpand hf hf₀ hfB,hexpand (ν := Measure.pi fun _ : ι => ρ) (h := fun j x => g (x j))
      (fun j => hg.comp (measurable_pi_apply j)) (fun _ _ => h₀ _) (fun _ _ => hB _),mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : ∑ i, k i = w+1 := (mem_piAntidiag.mp hk).1
    have hind : ∫ x : ι → X, ∏ i, g (x i)^k i ∂(Measure.pi fun _ => ρ) = ∏ i, ∫ x, g x^k i ∂ρ :=
      integral_fintype_prod_eq_prod (fun i x => g x^k i)
    rw [hind,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((hdom k).trans_eq (by rw [hk'])) (Nat.cast_nonneg _)
  refine h₁.trans ((mul_le_mul_of_nonneg_left (hmoment hg h₀ hB) (by positivity)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
