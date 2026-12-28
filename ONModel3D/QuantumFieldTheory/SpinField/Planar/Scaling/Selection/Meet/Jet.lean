module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

/-! Fixed-order evaluations at a moving letter displacement. The speed and
the displacement can approach zero independently. The coefficients only have
to be bounded one degree at a time, with no common radius of convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}
    {y : ι → E} {w : ι → ℝ} {p : ι → FormalMultilinearSeries ℝ E F}
    {k m N : ℕ}

/-- Both small parameters are on the same filter of actual visits. -/
structure Small (l : Filter ι) (y : ι → E) (w : ι → ℝ) : Prop where
  displacement : Tendsto y l (𝓝 0)
  speed : Tendsto w l (𝓝 0)
  nonneg : ∀ᶠ s in l, 0 ≤ w s

/-- The remainder required at the stationary endpoint. -/
def error (y : ι → E) (w : ι → ℝ) (k N : ℕ) (s : ι) : ℝ :=
  ‖y s‖ ^ (k + 1) + w s ^ N

/-- The radius determining the logarithmic window. -/
def scale (y : ι → E) (w : ι → ℝ) (N : ℕ) (s : ι) : ℝ :=
  ‖y s‖ + w s ^ N

/-- A separate eventual bound for each fixed coefficient. -/
def BoundedCoeff (l : Filter ι) (p : ι → FormalMultilinearSeries ℝ E F) : Prop :=
  ∀ i, (fun s => p s i) =O[l] fun _ => (1 : ℝ)

/-- One homogeneous term evaluated at the moving displacement. -/
def term (p : ι → FormalMultilinearSeries ℝ E F) (i : ℕ) (y : ι → E) (s : ι) : F :=
  p s i (fun _ => y s)

/-- Evaluation up to and including degree k. -/
def jet (p : ι → FormalMultilinearSeries ℝ E F) (k : ℕ) (y : ι → E) (s : ι) : F :=
  (p s).partialSum (k+1) (y s)

theorem jet_eq_sum (p : ι → FormalMultilinearSeries ℝ E F) (k : ℕ) (y : ι → E) (s : ι) :
    jet p k y s = ∑ i ∈ range (k+1), term p i y s := rfl

section
omit [NormedSpace ℝ E]

theorem Small.unit (h : Small l y w) : ∀ᶠ s in l, ‖y s‖ ≤ 1 :=
  h.displacement.norm.eventually_le_const (by simp)

theorem Small.error_nonneg (h : Small l y w) (k N : ℕ) : ∀ᶠ s in l, 0 ≤ error y w k N s :=
  h.nonneg.mono fun _ hw => add_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hw _)

theorem Small.scale_zero (h : Small l y w) (hN : 0 < N) :
    Tendsto (scale y w N) l (𝓝 0) := by
  unfold scale
  simpa only [norm_zero, zero_pow hN.ne', zero_add] using
    h.displacement.norm.add (h.speed.pow N)

theorem Small.error_zero (h : Small l y w) (hN : 0 < N) (k : ℕ) :
    Tendsto (error y w k N) l (𝓝 0) := by
  unfold error
  simpa only [norm_zero, zero_pow hN.ne', zero_pow (Nat.succ_ne_zero k), zero_add] using
    (h.displacement.norm.pow (k+1)).add (h.speed.pow N)

theorem Small.power (h : Small l y w) (k N : ℕ) :
    (fun s => ‖y s‖ ^ (k+1)) =O[l] error y w k N := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [h.nonneg] with s hs
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y s‖ ^ (k+1))]
  exact le_add_of_nonneg_right (pow_nonneg hs _)

theorem Small.speed_power (h : Small l y w) (k N : ℕ) :
    (fun s => w s ^ N) =O[l] error y w k N := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [h.nonneg] with s hs
  rw [Real.norm_of_nonneg (pow_nonneg hs N)]
  exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)

/-- Higher accuracy on the logarithmic window gives the two separate
remainders, even if one of them is much smaller than the other. -/
theorem Small.scale_power (h : Small l y w) {M : ℕ} (hM : N ≤ M) (hm : k < m) :
    (fun s => scale y w M s ^ m) =O[l] error y w k N := by
  apply IsBigO.of_bound (2 ^ (m-1))
  filter_upwards [h.nonneg, h.unit, h.speed.eventually_le_const zero_lt_one,
    h.error_nonneg k N] with s hs hy hw he
  rw [Real.norm_of_nonneg he, scale, error, Real.norm_of_nonneg
    (pow_nonneg (add_nonneg (norm_nonneg _) (pow_nonneg hs M)) _)]
  refine (add_pow_le (norm_nonneg _) (pow_nonneg hs M) m).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_of_le_one
    (norm_nonneg _) hy hm) ?_) (by positivity)
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hs hw (hM.trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem norm_power {d i : ℕ} (hy : Tendsto y l (𝓝 0)) (hi : d ≤ i) :
    (fun s => ‖y s‖ ^ i) =O[l] fun s => ‖y s‖ ^ d := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hy.norm.eventually_le_const (show ‖(0:E)‖ < 1 by simp)] with s hs
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y s‖ ^ i)]
  exact pow_le_pow_of_le_one (norm_nonneg _) hs hi

end

theorem term_bound (p : ι → FormalMultilinearSeries ℝ E F) (i : ℕ) (y : ι → E) (s : ι) :
    ‖term p i y s‖ ≤ ‖p s i‖ * ‖y s‖ ^ i := by
  simpa only [term, prod_const, card_univ, Fintype.card_fin] using
    (p s i).le_opNorm (fun _ => y s)

theorem BoundedCoeff.term_le (hp : BoundedCoeff l p) (i : ℕ) (y : ι → E) :
    term p i y =O[l] fun s => ‖y s‖ ^ i := by
  refine (IsBigO.of_norm_le (term_bound p i y)).trans ?_
  simpa only [one_mul] using
    (hp i).norm_left.mul (isBigO_refl (fun s => ‖y s‖ ^ i) l)

theorem BoundedCoeff.jet_le (hp : BoundedCoeff l p) (hy : Tendsto y l (𝓝 0)) (k : ℕ) :
    jet p k y =O[l] fun _ => (1 : ℝ) := by
  apply IsBigO.fun_sum (s := range (k+1)) (A := fun i => term p i y)
  intro i _
  simpa only [pow_zero] using (hp.term_le i y).trans (norm_power hy (Nat.zero_le i))

/-- Discarding finitely many high orders costs the first omitted power.
The upper cutoff is fixed before passing to the filter. -/
theorem BoundedCoeff.tail (hp : BoundedCoeff l p) (hy : Tendsto y l (𝓝 0)) (hm : k ≤ m) :
    (fun s => jet p m y s - jet p k y s) =O[l] fun s => ‖y s‖ ^ (k+1) := by
  have hb : (fun s => ∑ i ∈ Ico (k+1) (m+1), term p i y s) =O[l] fun s => ‖y s‖ ^ (k+1) :=
    IsBigO.fun_sum (A := fun i => term p i y) fun i hi =>
      (hp.term_le i y).trans (norm_power hy (mem_Ico.mp hi).1)
  exact hb.congr_left fun s => sum_Ico_eq_sub (fun i => term p i y s) (Nat.succ_le_succ hm)

/-- Lower the order of a high-accuracy evaluation to a prescribed degree. -/
theorem BoundedCoeff.lower (hp : BoundedCoeff l p) (h : Small l y w) {z : ι → F}
    {M R : ℕ} (hM : N ≤ M) (hR : k < R) (hm : k ≤ m)
    (hz : (fun s => jet p m y s - z s) =O[l] fun s => scale y w M s ^ R) :
    (fun s => jet p k y s - z s) =O[l] error y w k N := by
  have h₁ := hz.trans (h.scale_power hM hR)
  have h₂ := (hp.tail h.displacement hm).trans (h.power k N)
  exact (h₁.sub h₂).congr_left fun _ => sub_sub_sub_cancel_left _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
