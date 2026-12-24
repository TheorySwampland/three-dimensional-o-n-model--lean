module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The overlap of two independent copies of a positively associated finite
law. Its exponential moments are bounded by two centered moments of the sum of
the readings, continuity/scalar-variance/projection.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

variable {A ι : Type*} [Fintype A]

/-- The expectation of a finite weight. -/
def average (p f : A → ℝ) : ℝ := ∑ a, f a * p a

/-- A finite probability law under which increasing functions are positively
correlated. -/
structure Associated [Preorder A] (p : A → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1
  correlation : ∀ f g : A → ℝ, Monotone f → Monotone g →
    average p f * average p g ≤ average p (fun a => f a * g a)

theorem average_mono {p f g : A → ℝ} (hp : ∀ a, 0 ≤ p a) (h : ∀ a, f a ≤ g a) :
    average p f ≤ average p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (hp a)

theorem average_nonneg {p f : A → ℝ} (hp : ∀ a, 0 ≤ p a) (h : ∀ a, 0 ≤ f a) :
    0 ≤ average p f := Finset.sum_nonneg fun a _ => mul_nonneg (h a) (hp a)

theorem average_const {p : A → ℝ} (h : ∑ a, p a = 1) (c : ℝ) : average p (fun _ => c) = c := by
  rw [average, ← Finset.mul_sum, h, mul_one]

theorem average_mul (p f : A → ℝ) (c : ℝ) : average p (fun a => c * f a) = c * average p f := by
  rw [average, average, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem average_add (p f g : A → ℝ) :
    average p (fun a => f a + g a) = average p f + average p g := by
  simp only [average, add_mul, Finset.sum_add_distrib]

theorem average_sum (p : A → ℝ) (U : Finset ι) (f : ι → A → ℝ) :
    average p (fun a => ∑ x ∈ U, f x a) = ∑ x ∈ U, average p (f x) := by
  simp only [average, Finset.sum_mul]
  exact Finset.sum_comm

theorem average_sq_le {p f g : A → ℝ} (hp : ∀ a, 0 ≤ p a) :
    average p (fun a => f a * g a) ^ 2 ≤
      average p (fun a => f a ^ 2) * average p (fun a => g a ^ 2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun a _ => mul_nonneg (sq_nonneg _) (hp a)) (fun a _ => mul_nonneg (sq_nonneg _) (hp a))
    fun a _ => le_of_eq (by ring)

variable [Preorder A] {p : A → ℝ}

/-- The centered exponential moment of the sum of the readings. -/
def centered (p : A → ℝ) (X : ι → A → ℝ) (U : Finset ι) (t : ℝ) : ℝ :=
  average p fun a => Real.exp (t * ∑ x ∈ U, (X x a - average p (X x)))

variable {X : ι → A → ℝ} {U : Finset ι} {d : ι → ℝ} {t s h : ℝ}

theorem Associated.one_le (hp : Associated p) (d : ι → ℝ) (t : ℝ) :
    1 ≤ average p fun a => Real.exp (t * ∑ x ∈ U, d x * (X x a - average p (X x))) := by
  have he : average p (fun a => t * ∑ x ∈ U, d x * (X x a - average p (X x)) + 1) = 1 := by
    rw [average_add, average_mul, average_sum, average_const hp.total]
    have hz (x : ι) : average p (fun a => d x * (X x a - average p (X x))) = 0 := by
      rw [average_mul]
      have := average_add p (X x) fun _ => -average p (X x)
      rw [average_const hp.total, add_neg_cancel] at this
      simp only [sub_eq_add_neg, this, mul_zero]
    rw [Finset.sum_eq_zero fun x _ => hz x, mul_zero, zero_add]
  exact he.symm.trans_le (average_mono hp.nonneg fun a => Real.add_one_le_exp _)

theorem Associated.antitone (hp : Associated p) {f g : A → ℝ} (hf : Antitone f)
    (hg : Antitone g) : average p f * average p g ≤ average p (fun a => f a * g a) := by
  have h := hp.correlation (fun a => -1 * f a) (fun a => -1 * g a)
    (fun a b hab => by linarith only [hf hab]) (fun a b hab => by linarith only [hg hab])
  rw [average_mul, average_mul] at h
  refine (le_of_eq (by ring)).trans (h.trans_eq ?_)
  exact congrArg (average p) (funext fun a => by ring)

theorem Associated.weighted_le (hp : Associated p) (hX : ∀ x, Monotone (X x))
    (hd : ∀ x, d x ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    (average p fun a => Real.exp (t * ∑ x ∈ U, d x * (X x a - average p (X x)))) ≤
      centered p X U t := by
  let f (c : ι → ℝ) (a : A) := Real.exp (t * ∑ x ∈ U, c x * (X x a - average p (X x)))
  have hm (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (a b : A) (hab : a ≤ b) :
      ∑ x ∈ U, c x * (X x a - average p (X x)) ≤ ∑ x ∈ U, c x * (X x b - average p (X x)) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sub_le_sub_right (hX x hab) _) (hc x)
  have hd' (x : ι) : 0 ≤ 1 - d x := sub_nonneg.mpr (hd x).2
  have h : average p (f d) * average p (f fun x => 1 - d x) ≤ centered p X U t := by
    have he : centered p X U t = average p fun a => f d a * f (fun x => 1 - d x) a := by
      refine congrArg (average p) (funext fun a => ?_)
      unfold f
      rw [← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (fun z => Real.exp (t * z)) (Finset.sum_congr rfl fun x _ => by ring)
    rw [he]
    rcases le_total 0 t with ht | ht
    · exact hp.correlation _ _
        (fun a b hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hm d (fun x => (hd x).1) a b hab) ht))
        (fun a b hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm _ hd' a b hab) ht))
    · exact hp.antitone
        (fun a b hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (hm d (fun x => (hd x).1) a b hab) ht))
        (fun a b hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hm _ hd' a b hab) ht))
  exact (le_mul_of_one_le_right (average_nonneg hp.nonneg fun _ => (Real.exp_pos _).le)
    (hp.one_le _ t)).trans h

theorem Associated.signed_le (hp : Associated p) (hX : ∀ x, Monotone (X x))
    (hd : ∀ x, |d x| ≤ 1) (t : ℝ) :
    (average p fun a => Real.exp (t * ∑ x ∈ U, d x * (X x a - average p (X x)))) ^ 2 ≤
      centered p X U (2*t) * centered p X U (-(2*t)) := by
  let f (c : ι → ℝ) (t : ℝ) (a : A) := Real.exp (t * ∑ x ∈ U, c x * (X x a - average p (X x)))
  have hs (c : ι → ℝ) (t : ℝ) (a : A) : f c t a ^ 2 = f c (2*t) a := by
    unfold f
    rw [← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have he (a : A) : f d t a = f (fun x => max (d x) 0) t a * f (fun x => max (-d x) 0) (-t) a := by
    unfold f
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (t * ·) (Finset.sum_congr rfl fun x _ => ?_)
    rw [← sub_mul]
    refine congrArg (· * _) ?_
    rcases le_total 0 (d x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have h := average_sq_le (p := p) (f := f (fun x => max (d x) 0) t)
    (g := f (fun x => max (-d x) 0) (-t)) hp.nonneg
  simp only [hs, ← he] at h
  refine h.trans (mul_le_mul (hp.weighted_le hX (fun x => ⟨le_max_right _ _,
    max_le ((le_abs_self _).trans (hd x)) zero_le_one⟩) _) ?_
    (average_nonneg hp.nonneg fun _ => (Real.exp_pos _).le)
    (average_nonneg hp.nonneg fun _ => (Real.exp_pos _).le))
  rw [mul_neg]
  exact hp.weighted_le hX (fun x => ⟨le_max_right _ _,
    max_le ((neg_le_abs _).trans (hd x)) zero_le_one⟩) _

/-- The centered overlap of two independent copies. -/
theorem Associated.overlap_le (hp : Associated p) (hX : ∀ x, Monotone (X x))
    (hb : ∀ x a, |X x a| ≤ 1) (t : ℝ) :
    (∑ a, ∑ b, Real.exp (t * ∑ x ∈ U, (X x a * X x b - average p (X x) ^ 2)) * (p a * p b)) ≤
      centered p X U (2*t) * centered p X U (-(2*t)) := by
  let R := Real.sqrt (centered p X U (2*t) * centered p X U (-(2*t)))
  have hn : 0 ≤ centered p X U (2*t) * centered p X U (-(2*t)) :=
    mul_nonneg (average_nonneg hp.nonneg fun _ => (Real.exp_pos _).le)
      (average_nonneg hp.nonneg fun _ => (Real.exp_pos _).le)
  have hm (x : ι) : |average p (X x)| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (average_const hp.total (-1)).symm.trans_le
        (average_mono hp.nonneg fun a => (abs_le.mp (hb x a)).1)
    · exact (average_mono hp.nonneg fun a => (abs_le.mp (hb x a)).2).trans_eq
        (average_const hp.total 1)
  have hle (d : ι → ℝ) (hd : ∀ x, |d x| ≤ 1) :
      (average p fun a => Real.exp (t * ∑ x ∈ U, d x * (X x a - average p (X x)))) ≤ R :=
    Real.le_sqrt_of_sq_le (hp.signed_le hX hd t)
  calc
    _ = average p fun b => Real.exp (t * ∑ x ∈ U, average p (X x) * (X x b - average p (X x))) *
        average p fun a => Real.exp (t * ∑ x ∈ U, X x b * (X x a - average p (X x))) := by
      rw [average, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [average, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
      refine congrArg (fun z => Real.exp (t * z) * p a * p b) (Finset.sum_congr rfl fun x _ => ?_)
      ring
    _ ≤ average p fun b => R *
        Real.exp (t * ∑ x ∈ U, average p (X x) * (X x b - average p (X x))) :=
      average_mono hp.nonneg fun b => (mul_le_mul_of_nonneg_left (hle _ fun x => hb x b)
        (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    _ ≤ R * R := by
      rw [average_mul]
      exact mul_le_mul_of_nonneg_left (hle _ hm) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hn

/-- Two copies with a large mean rarely have a nonpositive overlap. -/
theorem Associated.mismatch_le (hp : Associated p) (hX : ∀ x, Monotone (X x))
    (hb : ∀ x a, |X x a| ≤ 1) (hs : 0 ≤ s) (hh : 0 ≤ h) (hU : U.Nonempty)
    (hm : U.card * h ≤ ∑ x ∈ U, average p (X x)) :
    (∑ a, ∑ b, (if (∑ x ∈ U, X x a * X x b) ≤ 0 then (1:ℝ) else 0) * (p a * p b)) ≤
      Real.exp (-(s * (U.card * h^2))) * (centered p X U (2*s) * centered p X U (-(2*s))) := by
  have hc : (0:ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hsq : U.card * h^2 ≤ ∑ x ∈ U, average p (X x) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := U) (f := fun x => average p (X x))
    have h2 := pow_le_pow_left₀ (mul_nonneg hc.le hh) hm 2
    refine le_of_mul_le_mul_left ?_ hc
    calc
      _ = (U.card * h)^2 := by ring
      _ ≤ _ := h2.trans h1
  have ho := hp.overlap_le (U := U) hX hb (-s)
  rw [show 2 * -s = -(2*s) by ring, neg_neg, mul_comm (centered p X U (-(2*s)))] at ho
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ho (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hp.nonneg a) (hp.nonneg b))
  rw [← Real.exp_add, Finset.sum_sub_distrib]
  split
  next hz =>
    refine Real.one_le_exp_iff.mpr ?_
    linarith only [mul_nonneg hs (sub_nonneg.mpr hsq), mul_nonneg hs (neg_nonneg.mpr hz)]
  next => exact (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
