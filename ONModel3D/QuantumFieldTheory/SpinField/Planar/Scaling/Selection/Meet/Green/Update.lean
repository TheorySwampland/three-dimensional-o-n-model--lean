module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real input may cost an arbitrarily small loss at each
fixed degree. Removing the linear term from the update gives a
uniform three-quarter power in its Lipschitz estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

section
variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {a : ι → ℝ}
    {x : ι → E} {q : ι → FormalMultilinearSeries ℝ E F}

/-- The real perturbation has almost one power of a, with the small
loss chosen after the degree. -/
def Input {E : Type*} [NormedAddCommGroup E] (l : Filter ι) (a : ι → ℝ) (x : ι → E) : Prop :=
  ∀ ε > (0:ℝ), x =O[l] rate a (1-ε)

omit [NormedSpace ℝ E] in
theorem input_of_envelope (ha : PositiveScale l a) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ δ > (0:ℝ), x =O[l] fun s => a s * exp (δ * (C * window a s))) :
    Input l a x := by
  intro ε hε
  let δ := ε / (C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ*C ≤ ε := by
    rw [show δ*C = ε*C/(C+1) by unfold δ; ring, div_le_iff₀ (by positivity)]
    linarith only [hε]
  have he := (scale_rate ha).mul (isBigO_refl (fun s => exp (δ * (C * window a s))) l)
  refine (h δ hδ).trans (he.trans (IsBigO.of_norm_eventuallyLE ?_))
  filter_upwards [ha.large] with s hs
  rw [rate, rate, Real.norm_of_nonneg (by positivity), ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hd (zero_le_one.trans hs)]

omit [NormedSpace ℝ E] in
theorem Input.small (h : Input l a x) : x =O[l] rate a (9/10) := by
  rw [show (9:ℝ)/10 = 1-1/10 by norm_num]
  exact h _ (by norm_num)

theorem Input.power (h : Input l a x) (hq : Controlled l a q)
    (i : ℕ) : term q i x =O[l] rate a (i-1/2) := by
  let ε := (1/2) / ((i:ℝ)+1)
  have hε : 0 < ε := by unfold ε; positivity
  refine (IsBigO.of_norm_le (term_bound q i x)).trans
    (((hq i _ hε).norm_left.mul ((h _ hε).norm_left.pow i)).congr_right ?_)
  intro s
  rw [rate_pow, rate_mul]
  exact congrArg (fun b => rate a b s) (by
    have he : ε * (i+1) = 1/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [he])

theorem Input.tail (h : Input l a x) (hq : Controlled l a q) (ha : PositiveScale l a)
    {m n : ℕ} (hm : m ≤ n) :
    (fun s => jet q n x s - jet q m x s) =O[l] rate a (m+1/2) := by
  have ht (i : ℕ) (hi : i ∈ Ico (m+1) (n+1)) : term q i x =O[l] rate a (m+1/2) := by
    have hu : (m:ℝ) + 1 ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    exact (h.power hq i).trans (rate_mono ha (by linarith only [hu]))
  refine (IsBigO.fun_sum (A := fun i => term q i x) ht).congr_left fun s => ?_
  exact sum_Ico_eq_sub (fun i => term q i x s) (Nat.succ_le_succ hm)

theorem Input.lower (h : Input l a x) (hq : Controlled l a q) (ha : PositiveScale l a)
    {m n : ℕ} (hm : m ≤ n) {u : ι → F}
    (he : (fun s => u s - jet q n x s) =O[l] rate a (m+1/2)) :
    (fun s => u s - jet q m x s) =O[l] rate a (m+1/2) :=
  (he.add (h.tail hq ha hm)).congr_left fun _ => sub_add_sub_cancel _ _ _

end

variable {ι F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {a : ι → ℝ} {x v : ι → F}
    {q : ι → FormalMultilinearSeries ℝ F G}

private theorem difference (q : FormalMultilinearSeries ℝ F G)
    {x v : F} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) {i : ℕ} (hi : 2 ≤ i) :
    ‖q i (fun _ => x) - q i (fun _ => v)‖ ≤
      i * (‖q i‖ * (‖x‖ + ‖v‖)) * ‖x-v‖ := by
  let u (z : F) := (fun _ : Fin i => z)
  have hu (z : F) : ‖u z‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg
    (norm_nonneg _)).mpr fun _ => le_rfl
  have hm : max ‖u x‖ ‖u v‖ ≤ 1 := max_le ((hu _).trans hx) ((hu _).trans hv)
  have hh : ‖u x - u v‖ ≤ ‖x - v‖ := hu (x - v)
  have ht := pow_le_of_le_one (le_trans (norm_nonneg _) (le_max_left _ _)) hm
    (show i-1 ≠ 0 by omega)
  have hs := ht.trans (max_le ((hu _).trans (le_add_of_nonneg_right (norm_nonneg _)))
    ((hu _).trans (le_add_of_nonneg_left (norm_nonneg _))))
  refine ((q i).norm_image_sub_le (u x) (u v)).trans ?_
  rw [Fintype.card_fin, mul_comm (‖q i‖) (i:ℝ), mul_assoc (i:ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    (Nat.cast_nonneg _)) hh (norm_nonneg _) (by positivity)

/-- Terms of total degree at least two in the local update. -/
def nonlinear (q : ι → FormalMultilinearSeries ℝ F G) (m : ℕ) (x : ι → F) (s : ι) :=
  ∑ i ∈ Ico 2 (m+1), term q i x s

theorem Controlled.lipschitz (hq : Controlled l a q) (ha : PositiveScale l a)
    (hx : x =O[l] rate a (9/10)) (hv : v =O[l] rate a (9/10)) (m : ℕ) :
    (fun s => nonlinear q m x s - nonlinear q m v s) =O[l]
      fun s => rate a (3/4) s * ‖x s - v s‖ := by
  have ht := rate_small ha (show (0:ℝ) < 9/10 by norm_num)
  have hu := (hx.trans_tendsto ht).norm.eventually_le_const (show ‖(0:F)‖ < 1 by simp)
  have hw := (hv.trans_tendsto ht).norm.eventually_le_const (show ‖(0:F)‖ < 1 by simp)
  simp only [nonlinear, ← sum_sub_distrib]
  apply IsBigO.fun_sum (A := fun i s => term q i x s - term q i v s)
  intro i hi
  have h₁ := (hq i _ (show (0:ℝ) < 3/20 by norm_num)).norm_left.mul
    (hx.norm_left.add hv.norm_left)
  have h₂ : (fun s => ‖q s i‖ * (‖x s‖ + ‖v s‖)) =O[l] rate a (3/4) := by
    exact h₁.congr_right (fun s => by rw [rate_mul]; norm_num)
  refine IsBigO.trans ?_ ((h₂.const_mul_left (i:ℝ)).mul
    (isBigO_refl (fun s => ‖x s - v s‖) l))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hu,hw] with s hs h₀
  exact difference (q s) hs h₀ (mem_Ico.mp hi).1

theorem nonlinear_eq (q : ι → FormalMultilinearSeries ℝ F G) {m : ℕ} (hm : 1 ≤ m)
    (x : ι → F) (s : ι) : nonlinear q m x s = jet q m x s - jet q 1 x s :=
  sum_Ico_eq_sub (fun i => term q i x s) (Nat.succ_le_succ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
