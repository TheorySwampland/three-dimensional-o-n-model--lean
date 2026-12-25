module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Diagonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Polar
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Still

/-! A table with nonnegative positive legs and arbitrary real negative legs is bounded by the
product of the seminorms of the negative legs, reconnect/trace.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle

open Finset MeasureTheory
open Duration (Window window windowed two spread windowed_re window_smul)
open Ratio.Far (level level_split)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem level_smul (p f : Window) (c : ℝ) : level i j ν p (c • f) = c ^ 2 * level i j ν p f := by
  have h1 : Ratio.defect i j ν p (c • f) (c • f) = c ^ 2 * Ratio.defect i j ν p f f := by
    rw [← Ratio.defectForm_apply, map_smul, map_smul, LinearMap.smul_apply, Ratio.defectForm_apply]
    simp only [smul_eq_mul]; ring
  have h2 : two i j ν p (c • f) = c * two i j ν p f := by
    rw [← Ratio.twoMap_apply, map_smul, Ratio.twoMap_apply, smul_eq_mul]
  rw [level, level, h1, h2]; ring

theorem level_add_le (hp : Ratio.Positive i j ν) {p : Window} (hp0 : 0 ≤ p) (f g : Window) :
    level i j ν p (f + g) ≤ 2 * level i j ν p f + 2 * level i j ν p g := by
  have h := level_split hp hp0 f (f + g) 1
  rw [add_sub_cancel_left] at h
  linarith

omit [Fintype ι] in
theorem level_sum_le (hp : Ratio.Positive i j ν) {p : Window} (hp0 : 0 ≤ p) {a : ι → Window}
    (ha : ∀ k, level i j ν p (a k) ≤ 1) (S : Finset ι) :
    level i j ν p (∑ k ∈ S, a k) ≤ 4 ^ #S := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, Combine.level_zero]; simp
  | insert k S hk ih =>
    rw [sum_insert hk, card_insert_of_notMem hk, pow_succ]
    have h1 := level_add_le hp hp0 (a k) (∑ k ∈ S, a k)
    have h2 : (1:ℝ) ≤ 4 ^ #S := one_le_pow₀ (by norm_num)
    linarith [ha k]

omit [DecidableEq ι] in
theorem windowed_scale (P : Multiset Window) (a : ι → Window) (c : ι → ℝ) :
    windowed i j ν P (univ.val.map fun k => c k • a k) =
      (∏ k, c k) * windowed i j ν P (univ.val.map a) := by
  rw [windowed_re, windowed_re, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← Complex.re_ofReal_mul]
  congr 1
  simp only [spread, Multiset.map_map, Function.comp_def, window_smul, map_mul, Complex.conj_ofReal,
    Multiset.prod_map_mul]
  push_cast
  rw [mul_left_comm]
  rfl

/-- The constant of the order `n`. -/
def cost (n : ℕ) : ℝ := 2 ^ n * ((n.factorial : ℝ) ^ 2 * (2 ^ n) ^ n)

theorem cost_pos (n : ℕ) : 0 < cost n := by unfold cost; positivity

theorem power_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p : Window} (hp : 0 ≤ p)
    (a : ι → Window) {b : ι → ℝ} (hb : ∀ k, 0 < b k) (ha : ∀ k, level i j ν p (a k) ≤ b k ^ 2) :
    |windowed i j ν (.replicate (Fintype.card ι) p) (univ.val.map a)| ≤
      cost (Fintype.card ι) * ∏ k, b k := by
  have hpos := Product.positive hij h
  let a' k := (b k)⁻¹ • a k
  have ha' (k : ι) : level i j ν p (a' k) ≤ 1 := by
    rw [level_smul, inv_pow, inv_mul_le_iff₀ (pow_pos (hb k) 2), mul_one]
    exact ha k
  have h1 : |windowed i j ν (univ.val.map a') (.replicate (Fintype.card ι) p)| ≤
      cost (Fintype.card ι) := by
    refine polar_le a' _ fun S => ?_
    rw [windowed_swap]
    refine windowed_diagonal h hij hp _ (by positivity) ((level_sum_le hpos hp ha' S).trans ?_) _
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) (card_le_univ S)
  have h2 : a = fun k => b k • a' k := by
    funext k
    simp only [a']
    rw [smul_smul, mul_inv_cancel₀ (hb k).ne', one_smul]
  have hB : 0 < ∏ k, b k := prod_pos fun k _ => hb k
  rw [h2, windowed_scale, abs_mul, abs_of_pos hB, mul_comm, windowed_swap]
  exact mul_le_mul_of_nonneg_right h1 hB.le

/-- The bound for arbitrary nonnegative positive legs. -/
theorem family_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {P : ι → Window}
    (hP : ∀ k, 0 ≤ P k) (a : ι → Window) {b : ι → ℝ} (hb : ∀ k, 0 < b k)
    (ha : ∀ (S : Finset ι) (k : ι), level i j ν (∑ l ∈ S, P l) (a k) ≤ b k ^ 2) :
    |windowed i j ν (univ.val.map P) (univ.val.map a)| ≤
      2 ^ Fintype.card ι * (cost (Fintype.card ι) * ∏ k, b k) :=
  polar_le P _ fun S => power_le h hij (sum_nonneg fun k _ => hP k) a hb (ha S)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle
end
