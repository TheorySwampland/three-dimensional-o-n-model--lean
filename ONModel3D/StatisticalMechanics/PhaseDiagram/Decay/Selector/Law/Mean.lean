module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Evidence
public import Mathlib.Algebra.Order.Chebyshev

/-! The mean of the regularized reciprocal tube times on a circle. Both the mean
and its inverse have uniform integral bounds, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open scoped Classical ENNReal Topology

variable {k J : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
  {B κ : ℝ} {X : Ω → Fin k → ℝ}

/-- Arithmetic mean over the levels. -/
def avg (a : Fin k → ℝ) := (∑ i, a i) / k

/-- The mean weight of a mark. -/
def weight (κ : ℝ) (a : Fin k → ℝ) := avg fun i => (a i + κ)⁻¹

theorem avg_const (hk : 0 < k) (b : ℝ) : avg (fun _ : Fin k => b) = b := by
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  rw [avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h.ne']

theorem avg_mono {a b : Fin k → ℝ} (h : ∀ i, a i ≤ b i) : avg a ≤ avg b :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_le (hk : 0 < k) {a : Fin k → ℝ} {b : ℝ} (h : ∀ i, a i ≤ b) : avg a ≤ b :=
  (avg_mono (b := fun _ => b) h).trans_eq (avg_const hk b)

theorem weight_mem (hk : 0 < k) (hκ : 0 < κ) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    weight κ a ∈ Set.Ioc 0 κ⁻¹ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h (i : Fin k) : 0 < a i + κ := add_pos_of_nonneg_of_pos (ha i) hκ
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨div_pos (sum_pos (fun i _ => inv_pos.mpr (h i)) univ_nonempty) hk',
    avg_le hk fun i => inv_anti₀ hκ (le_add_of_nonneg_left (ha i))⟩

theorem inv_weight_le (hk : 0 < k) (hκ : 0 < κ) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (weight κ a)⁻¹ ≤ avg fun i => a i + κ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let b := fun i => a i + κ
  have h (i : Fin k) : 0 < b i := add_pos_of_nonneg_of_pos (ha i) hκ
  have h1 : AntivaryOn (fun i => (b i)⁻¹) b ↑(univ : Finset (Fin k)) :=
    fun i _ j _ hij => inv_anti₀ (h i) hij.le
  have h2 := h1.card_mul_sum_le_sum_mul_sum
  rw [sum_congr rfl fun i _ => inv_mul_cancel₀ (h i).ne', sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  rw [inv_le_iff_one_le_mul₀ (weight_mem hk hκ ha).1, mul_comm]
  change 1 ≤ ((∑ i, (b i)⁻¹) / k) * ((∑ i, b i) / k)
  rw [div_mul_div_comm, one_le_div (by positivity)]
  exact h2

theorem avg_pow_le (hk : 0 < k) (a b : Fin k → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    |avg a - avg b| ^ p ≤ avg fun i => |a i - b i| ^ p := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun i => |a i - b i|)
    (fun i _ => abs_nonneg _) p
  rw [card_univ, Fintype.card_fin] at h1
  rw [avg, avg, avg, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hk', div_pow, pow_succ (k : ℝ)]
  rw [div_le_div_iff₀ (by positivity) hk']
  have h2 := (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) (p + 1)).trans h1
  exact (mul_le_mul_of_nonneg_right h2 hk'.le).trans_eq (by ring)

theorem measurable_avg {Y : Ω → Fin k → ℝ} (hY : ∀ i, Measurable (fun ω => Y ω i)) :
    Measurable (fun ω => avg (Y ω)) :=
  (Finset.measurable_fun_sum _ fun i _ => hY i).div_const _

theorem measurable_weight (κ : ℝ) (hX : ∀ i, Measurable (fun ω => X ω i)) :
    Measurable (fun ω => weight κ (X ω)) :=
  measurable_avg (Y := fun ω i => (X ω i + κ)⁻¹) fun i => ((hX i).add_const _).inv

theorem integral_avg {Y : Ω → Fin k → ℝ} (hY : ∀ i, Integrable (fun ω => Y ω i) m) :
    Integrable (fun ω => avg (Y ω)) m ∧
      ∫ ω, avg (Y ω) ∂m = avg (fun i => ∫ ω, Y ω i ∂m) := by
  refine ⟨(integrable_finsetSum _ fun i _ => hY i).div_const _, ?_⟩
  rw [avg, ← integral_finsetSum _ fun i _ => hY i, ← integral_div]
  rfl

/-- Bounds uniform over all levels of the circle times. -/
structure Sample (B : ℝ) (J : ℕ) (m : Measure Ω) (X : Ω → Fin k → ℝ) : Prop where
  meas : ∀ i, Measurable fun ω => X ω i
  growth : ∀ i, Weight.Growth B J (m.map fun ω => X ω i)

theorem Sample.half (h : Sample B J m X) : ∀ᵐ ω ∂m, ∀ i, 0 ≤ X ω i :=
  ae_all_iff.mpr fun i => ae_of_ae_map (h.meas i).aemeasurable (h.growth i).half

theorem Sample.moment (h : Sample B J m X) (i : Fin k) {p : ℕ} (hp : p ≤ J) :
    Integrable (fun ω => X ω i ^ p) m ∧
      ∫ ω, X ω i ^ p ∂m ≤ B ^ (p + 1) * (p.factorial : ℝ) ^ 2 := by
  have h1 := (h.growth i).integrable _ hp
  have h2 := (h.growth i).bound _ hp
  rw [integral_map (h.meas i).aemeasurable h1.aestronglyMeasurable] at h2
  exact ⟨(integrable_map_measure h1.aestronglyMeasurable (h.meas i).aemeasurable).mp h1, h2⟩

theorem Sample.inverse [IsFiniteMeasure m] (hk : 0 < k) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (h : Sample B J m X) (hJ : 1 ≤ J) (hm : m.real Set.univ ≤ B) :
    Integrable (fun ω => (weight κ (X ω))⁻¹) m ∧ ∫ ω, (weight κ (X ω))⁻¹ ∂m ≤ B ^ 2 + B := by
  have h1 (i : Fin k) : Integrable (fun ω => X ω i) m ∧ ∫ ω, X ω i ∂m ≤ B ^ 2 := by
    simpa using h.moment i hJ
  have h2 := integral_avg (Y := fun ω i => X ω i + κ)
    (fun i => (h1 i).1.add (integrable_const _) : ∀ i, Integrable (fun ω => X ω i + κ) m)
  have h3 : Integrable (fun ω => (weight κ (X ω))⁻¹) m := by
    refine h2.1.mono' (measurable_weight κ h.meas).inv.aestronglyMeasurable (h.half.mono fun ω hω => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (weight_mem hk hκ hω).1.le)]
    exact inv_weight_le hk hκ hω
  refine ⟨h3, (integral_mono_ae h3 h2.1 (h.half.mono fun _ hω => inv_weight_le hk hκ hω)).trans
    (h2.2.le.trans (avg_le hk fun i => ?_))⟩
  rw [integral_add (h1 i).1 (integrable_const _), integral_const, smul_eq_mul]
  exact add_le_add (h1 i).2 ((mul_le_of_le_one_right measureReal_nonneg hκ').trans hm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
