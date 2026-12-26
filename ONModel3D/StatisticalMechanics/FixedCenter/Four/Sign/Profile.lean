module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Result
import Mathlib.Tactic

/-! Restrict both column tests to an arbitrary family of vertices. The
coefficients of repeated vertices are added before applying the test. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open Finset
open Column (mag pair same)
open scoped Matrix

variable {V T : Type} [Fintype V] [Fintype T] {N : ℕ+} {a b : Fin N}
  {L : ((V → Spin N) → ℝ) → ℝ}

structure Tests (L : ((V → Spin N) → ℝ) → ℝ) (a b : Fin N) : Prop where
  nonneg : ∀ i, 0 ≤ mag L a i
  le_one : ∀ i, mag L a i ≤ 1
  high : ∀ c : V → ℝ, 0 ≤ c → ∀ j,
    ∑ i, c i * triple L a b i j ≤ constant * mag L a j * (1 + Real.log (1 / mag L a j)) ^ 2 *
      Real.sqrt ((∑ i, c i * mag L a i) ^ 2 + ∑ i, ∑ k, c i * c k * pair L b i k)
  low : ∀ c : V → ℝ, 0 ≤ c → ∀ j,
    mag L a j * ((∑ i, c i * mag L a i) -
      4 * (1 + Real.log (1 / mag L a j)) * Real.sqrt (∑ i, ∑ k, c i * c k * pair L b i k)) ≤
      ∑ i, c i * Real.sqrt (same L a b i j * (same L a b i j + 2 * pair L b i j))

section Collect

variable [DecidableEq V] (x : T → V) (c : T → ℝ)

def profile (i : V) : ℝ := ∑ j, if i = x j then c j else 0

omit [Fintype V] in
theorem profile_nonneg (hc : 0 ≤ c) : 0 ≤ profile x c := by
  intro i
  refine sum_nonneg fun j _ => ?_
  split
  · exact hc j
  · exact le_rfl

theorem sum_profile (f : V → ℝ) :
    ∑ i, profile x c i * f i = ∑ j, c j * f (x j) := by
  simp only [profile, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem sum_profile_pair (F : V → V → ℝ) :
    ∑ i, ∑ k, profile x c i * profile x c k * F i k =
      ∑ j, ∑ l, c j * c l * F (x j) (x l) := by
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_profile x c (fun i => ∑ k, profile x c k * F i k)]
  exact sum_congr rfl fun j _ => congrArg (c j * ·) (sum_profile x c (F (x j)))

theorem profile_matrix (K : Matrix T T ℝ) (F : V → V → ℝ) (hK : ∀ i j, K i j = F (x i) (x j)) :
    ∑ i, ∑ k, profile x c i * profile x c k * F i k = c ⬝ᵥ K *ᵥ c := by
  rw [sum_profile_pair, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact sum_congr rfl fun l _ => by rw [hK]; ring

end Collect

theorem Tests.columns {t : ℝ} (h : Tests L a b) (ht : Small t) (x : T → V) (d : Upper.Data T)
    (hm : ∀ i, d.x i = mag L a (x i))
    (hk : ∀ i j, d.K i j = pair L b (x i) (x j))
    (hb : ∀ i j, d.B i j = same L a b (x i) (x j))
    (hH : ∀ i j, d.H i j = triple L a b (x i) (x j)) :
    Upper.Columns d t (Upper.slack t) := by
  classical
  have hp (i) : 0 ≤ d.x i := (h.nonneg (x i)).trans_eq (hm i).symm
  have hu (i) : d.x i ≤ 1 := (hm i).trans_le (h.le_one _)
  constructor
  · intro j hj c hc
    have he := h.high _ (profile_nonneg x c hc) (x j)
    rw [profile_matrix x c d.K _ hk, sum_profile x c (fun i => triple L a b i (x j)),
      sum_profile x c (mag L a), ← hm j] at he
    simp only [← hm, ← hH] at he
    refine he.trans ?_
    rw [mul_right_comm constant]
    have hx := sum_nonneg (s := univ) fun i _ => mul_nonneg (hc i) (hp i)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (ht.bounds hj (hu j)).1 (hp _))
      (sqrt_add hx _) (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hp _))
  · intro j hj c hc
    have he := h.low _ (profile_nonneg x c hc) (x j)
    rw [profile_matrix x c d.K _ hk, sum_profile x c (mag L a), ← hm j,
      sum_profile x c (fun i => Real.sqrt (same L a b i (x j) *
        (same L a b i (x j) + 2 * pair L b i (x j))))] at he
    simp only [← hm, ← hb, ← hk] at he
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (ht.bounds hj (hu j)).2 (Real.sqrt_nonneg _)) _) (hp _)) he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
