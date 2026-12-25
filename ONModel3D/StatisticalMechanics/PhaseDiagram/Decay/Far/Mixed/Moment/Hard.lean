module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Moment.Binomial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Second
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Swap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Sum

/-! The hard double labels with two far legs. At order zero in the balanced
pairs, the quadratic pairing is precisely the quantity in `Lower`. At higher
orders each extra pair costs a magnetic response, by Rayleigh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Duration (spread spread_cons windowed_re continuous_spread two)
open Constant (mild spread_left continuous_mild)

variable {B : Finset Site} {v : Site → ℝ} {f : Site → Window} {U W : Window}
  {P M : Multiset Window}
open Duration (unit unit_nonneg)
open Constant (hard)
open Ratio.Far (seed seed_nonneg sum_seed)
open Decay.Graph.State (mass)

variable {u K R : ℝ} {m : ℕ}

theorem hard_mild (m : ℕ) (u : ℝ) :
    hard i j m u = mild i j (box (2 ^ m)) (fun x => seed (2 ^ m) x / u) unit := by
  funext σ
  simp only [hard, mild, twin, Duration.window_unit]

theorem hard_exact (h : BoundaryState β ν) (hij : i ≠ j) (m : ℕ) (hu : 0 < u) (U W : Window) :
    ∑ x ∈ box (2 ^ m), ∑ y ∈ box (2 ^ m), seed (2 ^ m) x * seed (2 ^ m) y *
        share i j ν (pair x y) U W 2 =
      u ^ 2 * weigh i j ν U W 0 (fun σ => hard i j m u σ ^ 2) := by
  rw [hard_mild, weigh_square h hij, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : Multiset.replicate 2 W + Multiset.replicate (4 - 2) U = tail U W 0 := by
    simp only [tail, show 4 - 2 = 2 by rfl, show 0 + 2 = 2 by rfl,
      Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add, zero_add]
  rw [share, he]
  norm_num [pair, Nat.factorial, Multiset.insert_eq_cons]
  field_simp

theorem hard_table (h : BoundaryState β ν) (hij : i ≠ j) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hu : 0 < u) (hK : 2 ≤ K) (hR : 0 < R) (hc : two i j ν U (U + W) ≤ K * R)
    (ha : ∀ x ∈ box (2 ^ m), mass i j ν (U + W) {unit x, unit x} ≤ 8 * u)
    {x y : Site} (hx : x ∈ box (2 ^ m)) (hy : y ∈ box (2 ^ m)) (k : ℕ) :
    windowed i j ν (unit x ::ₘ unit x ::ₘ unit y ::ₘ unit y ::ₘ Multiset.replicate k U)
      (tail U W k) ≤ (k + 4).factorial * ((K * R) ^ k * ((8 * u) * (8 * u))) := by
  let A := U + W
  let P := Multiset.replicate k U + pair x y
  have hA : 0 ≤ A := add_nonneg hU hW
  have hP₀ : ∀ g ∈ pair x y, 0 ≤ g := by simp [pair, unit_nonneg]
  have hP : ∀ g ∈ P, 0 ≤ g := fun g hg => by
    rcases Multiset.mem_add.mp hg with hg | hg
    exacts [Multiset.eq_of_mem_replicate hg ▸ hU, hP₀ _ hg]
  have hT : ∀ g ∈ tail U W k, 0 ≤ g ∧ g ≤ A := by
    simp only [tail, Multiset.forall_mem_cons]
    have h1 : 0 ≤ W ∧ W ≤ A := ⟨hW, le_add_of_nonneg_left hU⟩
    exact ⟨h1, h1, fun g hg => Multiset.eq_of_mem_replicate hg ▸ ⟨hU, le_add_of_nonneg_right hW⟩⟩
  have h1 := Duration.replace_le (Duration.positive h hij) hP hA _ hT 0 (by simp)
  have hd : P.card = k + 4 := by simp [P, pair, add_assoc]
  have he : P = unit x ::ₘ unit x ::ₘ unit y ::ₘ unit y ::ₘ Multiset.replicate k U := by
    simp only [P, pair, add_comm (Multiset.replicate k U), Multiset.insert_eq_cons,
      Multiset.cons_add, Multiset.singleton_add]
  rw [add_zero, add_zero, show (tail U W k).card = k + 4 by simp [tail, add_assoc]] at h1
  rw [← he]
  refine h1.trans ?_
  have h2 := Backward.mass_add_le h hij hA hP₀ (Q := Multiset.replicate k U)
    (show 0 ≤ K * R by positivity) fun g hg => Multiset.eq_of_mem_replicate hg ▸ ⟨hU, hc⟩
  rw [Multiset.card_replicate] at h2
  have h3 : mass i j ν A (pair x y) ≤ 8 * u * (8 * u) :=
    (Backward.Double.pair_le h hij hA x y).trans (mul_le_mul (ha x hx) (ha y hy)
      (Backward.mass_nonneg h hij hA (by simp [unit_nonneg])) (by positivity))
  have h4 : mass i j ν A P ≤ (K * R) ^ k * (8 * u * (8 * u)) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [mass, hd, div_le_iff₀ (by positivity)] at h4
  exact h4.trans_eq (mul_comm _ _)

/-- The trigonometric pairing of the hard labels at every magnetic order. -/
theorem hard_bound (h : BoundaryState β ν) (hij : i ≠ j) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hu : 0 < u) (hK : 2 ≤ K) (hR : 0 < R) (hc : two i j ν U (U + W) ≤ K * R)
    (ha : ∀ x ∈ box (2 ^ m), mass i j ν (U + W) {unit x, unit x} ≤ 8 * u)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    |weigh i j ν U W k (fun σ => cosine t (hard i j m u σ))| ≤
      (k + 4).factorial * K ^ (k + 4) * R ^ k := by
  refine (cosine_le h hij hU hW (fun x => div_nonneg (seed_nonneg (2 ^ m) x) hu.le)
    (box (2 ^ m)) k ht).trans ?_
  change weigh i j ν U W k (fun σ => hard i j m u σ ^ 2) ≤ _
  rw [hard_mild, weigh_square h hij]
  let p := seed (2 ^ m)
  let A : ℝ := (k + 4).factorial * (K * R) ^ k * 64
  have hp : ∑ x ∈ box (2 ^ m), p x = 1 := sum_seed subset_rfl
  calc _ ≤ 1 / 4 * ∑ x ∈ box (2 ^ m), ∑ y ∈ box (2 ^ m), p x * p y * A := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => sum_le_sum fun y hy => ?_)
          (by norm_num)
        refine (mul_le_mul_of_nonneg_left (hard_table h hij hU hW hu hK hR hc ha hx hy k)
          (mul_nonneg (div_nonneg (seed_nonneg _ x) hu.le)
            (div_nonneg (seed_nonneg _ y) hu.le))).trans_eq ?_
        simp only [p, A]
        field_simp
        norm_num
      _ = (k + 4).factorial * K ^ k * 16 * R ^ k := by
        simp only [← sum_mul, ← mul_sum, hp, one_mul, A]
        ring
      _ ≤ _ := by
        rw [pow_add K, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (show (16 : ℝ) ≤ K ^ 4 by nlinarith [pow_le_pow_left₀ zero_le_two hK 4])
          (by positivity)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
