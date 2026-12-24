module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Sign
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp

/-! Integrals of monomials in the complex coordinates of a spin. A monomial
which is not balanced changes sign under a rotation or a reflection of the
sphere, and a balanced one is nonnegative, continuity/charge-sum.md, lines
24–35. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {N : ℕ+} (p : Pairing N)

namespace Pairing

/-- The pairing restricted to one pair of coordinates. -/
def single (c : Fin N) : Pairing N where
  swap d := if d = c ∨ d = p.swap c then p.swap d else d
  sign d := if d = c ∨ d = p.swap c then p.sign d else 0
  involutive d := by
    by_cases h : d = c ∨ d = p.swap c
    · have h' : p.swap d = c ∨ p.swap d = p.swap c := by
        rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (p.involutive c)
      rw [ite_eq_left h, ite_eq_left h', p.involutive]
    · rw [ite_eq_right h, ite_eq_right h]
  values d := by
    split_ifs
    · exact p.values d
    · exact Or.inl rfl
  odd d := by
    by_cases h : d = c ∨ d = p.swap c
    · have h' : p.swap d = c ∨ p.swap d = p.swap c := by
        rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (p.involutive c)
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left h', p.odd]
    · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  fixed d h := by
    by_cases hd : d = c ∨ d = p.swap c
    · rw [ite_eq_left hd] at h ⊢
      exact p.fixed d h
    · rw [ite_eq_right hd]

/-- The phase of a coordinate under the rotation of one pair. -/
def phase (c : Fin N) (t : ℝ) (d : Fin N) : ℂ :=
  if d = c then Complex.exp (t * Complex.I)
  else if d = p.swap c then Complex.exp (-(t * Complex.I)) else 1

theorem swap_ne {c : Fin N} (h : p.sign c = -1) : p.swap c ≠ c := by
  intro he
  have ho := p.odd c
  rw [he, h] at ho
  norm_num at ho

theorem coordinate_single {c : Fin N} (h : p.sign c = -1) (t : ℝ) (x : SpinSpace N) (d : Fin N) :
    p.coordinate d ((p.single c).turn.rotate t x) = p.phase c t d * p.coordinate d x := by
  let T := (p.single c).turn
  have hne := p.swap_ne h
  have hs : p.sign (p.swap c) = 1 := by rw [p.odd, h, neg_neg]
  have hr (k : Fin N) : T.rotate t x k = x k + (1 - Real.cos t) * T.op (T.op x) k +
      Real.sin t * T.op x k := rfl
  have q1 : (p.single c).sign c = -1 := (ite_eq_left (Or.inl rfl)).trans h
  have q2 : (p.single c).swap c = p.swap c := ite_eq_left (Or.inl rfl)
  have q3 : (p.single c).sign (p.swap c) = 1 := (ite_eq_left (Or.inr rfl)).trans hs
  have q4 : (p.single c).swap (p.swap c) = c := (ite_eq_left (Or.inr rfl)).trans (p.involutive c)
  have h1 : T.rotate t x c = Real.cos t * x c - Real.sin t * x (p.swap c) := by
    rw [hr, turn_op, turn_op, turn_op, q2, q1, q3, q4]
    ring
  have h2 : T.rotate t x (p.swap c) = Real.cos t * x (p.swap c) + Real.sin t * x c := by
    rw [hr, turn_op, turn_op, turn_op, q4, q3, q1, q2]
    ring
  have h3 (k : Fin N) (hc : k ≠ c) (hk : k ≠ p.swap c) : T.rotate t x k = x k := by
    have hz : (p.single c).sign k = 0 := ite_eq_right (by simp only [hc, hk, or_self, not_false_iff])
    rw [hr, turn_op, turn_op, turn_op, hz]
    ring
  have he : Complex.exp (t * Complex.I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he' : Complex.exp (-(t * Complex.I)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin, neg_mul, sub_eq_add_neg]
  change p.coordinate d (T.rotate t x) = _
  by_cases hd : d = c
  · subst d
    rw [phase, ite_eq_left rfl, he, p.coordinate_neg h, p.coordinate_neg h, h1, h2]
    push_cast
    linear_combination (-(Complex.sin t) * x (p.swap c)) * Complex.I_mul_I
  · by_cases hd' : d = p.swap c
    · subst d
      rw [phase, ite_eq_right hd, ite_eq_left rfl, he', p.coordinate_one hs, p.coordinate_one hs, p.involutive,
        h1, h2]
      push_cast
      linear_combination (-(Complex.sin t) * x (p.swap c)) * Complex.I_mul_I
    · rw [phase, ite_eq_right hd, ite_eq_right hd', one_mul]
      have hc' : p.swap d ≠ c := fun hh => hd' (by rw [← hh, p.involutive])
      have hk' : p.swap d ≠ p.swap c := fun hh => hd (by rw [← p.involutive d, hh, p.involutive])
      unfold coordinate
      rw [h3 d hd hd', h3 _ hc' hk']

/-- The product of powers of the coordinates of a spin. -/
def monomial (e : Fin N → ℕ) (s : Spin N) : ℂ := ∏ c, (p.coordinate c s.val)^(e c)

theorem continuous_monomial (e : Fin N → ℕ) : Continuous (p.monomial e) :=
  continuous_finsetProd _ fun c _ =>
    ((p.continuous_coordinate c).comp continuous_subtypeVal).pow (e c)

theorem integral_monomial_eq (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (f : Spin N → ℂ) :
    (∫ s, f (rotateSpin U s) ∂sphereLaw N) = ∫ s, f s ∂sphereLaw N :=
  (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding f

theorem integral_zero_of_neg {f : Spin N → ℂ} (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (h : ∀ s, f (rotateSpin U s) = -f s) : (∫ s, f s ∂sphereLaw N) = 0 := by
  have he := integral_monomial_eq U f
  simp only [h, integral_neg] at he
  linear_combination -(1/2) * he

/-- The reflection of one coordinate. -/
def flip (c : Fin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  LinearIsometryEquiv.piLpCongrRight 2 fun d : Fin N =>
    if d = c then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flip_apply (c d : Fin N) (x : SpinSpace N) :
    flip c x d = if d = c then -x d else x d := by
  change (if d = c then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x d) = _
  split_ifs <;> rfl

theorem coordinate_flip {c : Fin N} (h : p.sign c = 0) (x : SpinSpace N) (d : Fin N) :
    p.coordinate d (flip c x) = (if d = c then -1 else 1) * p.coordinate d x := by
  by_cases hd : d = c
  · subst d
    rw [ite_eq_left rfl, p.coordinate_zero h, p.coordinate_zero h, flip_apply, ite_eq_left rfl]
    push_cast
    ring
  · rw [ite_eq_right hd, one_mul]
    have hs : p.swap d ≠ c := fun hh => hd (by rw [← p.involutive d, hh, p.fixed c h])
    unfold coordinate
    rw [flip_apply, flip_apply, ite_eq_right hd, ite_eq_right hs]

theorem monomial_balanced {e : Fin N → ℕ} (h1 : ∀ c, p.sign c = -1 → e c = e (p.swap c))
    (h2 : ∀ c, p.sign c = 0 → Even (e c)) (s : Spin N) : 0 ≤ p.monomial e s := by
  classical
  let u (c : Fin N) := (p.coordinate c s.val)^(e c)
  have hz (c : Fin N) (h : p.sign c = 0) : 0 ≤ u c := by
    unfold u
    rw [p.coordinate_zero h, ← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr ((h2 c h).pow_nonneg _)
  have hp (c : Fin N) (h : p.sign c = -1) : 0 ≤ u c * u (p.swap c) := by
    unfold u
    rw [← h1 c h, ← mul_pow, ← p.coordinate_conj, Complex.mul_conj, ← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (pow_nonneg (Complex.normSq_nonneg _) _)
  let S0 := Finset.univ.filter fun c => p.sign c = 0
  let S1 := Finset.univ.filter fun c => p.sign c = 1
  let S2 := Finset.univ.filter fun c => p.sign c = -1
  have hsplit : ∏ c, u c = (∏ c ∈ S0, u c) * ((∏ c ∈ S2, u c) * ∏ c ∈ S1, u c) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c => p.sign c = 0)]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun c => p.sign c = -1), Finset.filter_filter,
      Finset.filter_filter]
    congr 1
    · refine Finset.prod_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by rw [h]; norm_num, h⟩
    · refine Finset.prod_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨ha, hb⟩
        rcases p.values c with h | h | h
        · exact absurd h ha
        · exact h
        · exact absurd h hb
      · exact fun h => ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩
  have hswap : ∏ c ∈ S1, u c = ∏ c ∈ S2, u (p.swap c) := by
    refine Finset.prod_nbij' p.swap p.swap ?_ ?_ (fun c _ => p.involutive c)
      (fun c _ => p.involutive c) (fun c _ => by rw [p.involutive])
    · intro c hc
      have := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [p.odd, this]⟩
    · intro c hc
      have := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [p.odd, this, neg_neg]⟩
  change 0 ≤ ∏ c, u c
  rw [hsplit, hswap, ← Finset.prod_mul_distrib]
  exact mul_nonneg (Finset.prod_nonneg fun c hc => hz c (Finset.mem_filter.mp hc).2)
    (Finset.prod_nonneg fun c hc => hp c (Finset.mem_filter.mp hc).2)

theorem integral_monomial_nonneg (e : Fin N → ℕ) :
    0 ≤ ∫ s, p.monomial e s ∂sphereLaw N := by
  classical
  by_cases h1 : ∃ c, p.sign c = -1 ∧ e c ≠ e (p.swap c)
  · obtain ⟨c, hc, he⟩ := h1
    let t := Real.pi / ((e c : ℝ) - e (p.swap c))
    have hd : (e c : ℝ) - e (p.swap c) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne he)
    refine (integral_zero_of_neg ((p.single c).turn.rotation t) fun s => ?_).ge
    change ∏ d, (p.coordinate d ((p.single c).turn.rotate t s.val))^(e d) = _
    simp only [p.coordinate_single hc, mul_pow, Finset.prod_mul_distrib]
    have hph : ∏ d, (p.phase c t d)^(e d) = -1 := by
      rw [Finset.prod_eq_mul c (p.swap c) (p.swap_ne hc).symm]
      · rw [phase, phase, ite_eq_left rfl, ite_eq_right (p.swap_ne hc), ite_eq_left rfl, ← Complex.exp_natCast_mul,
          ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
        congr 1
        have ht : (t : ℂ) * ((e c : ℂ) - e (p.swap c)) = Real.pi := by
          have : t * ((e c : ℝ) - e (p.swap c)) = Real.pi := div_mul_cancel₀ Real.pi hd
          rw [← this]
          push_cast
          rfl
        linear_combination Complex.I * ht
      · intro d _ hh
        rw [phase, ite_eq_right hh.1, ite_eq_right hh.2, one_pow]
      · exact fun h => absurd (Finset.mem_univ _) h
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hph, neg_one_mul]
    rfl
  · by_cases h2 : ∃ c, p.sign c = 0 ∧ Odd (e c)
    · obtain ⟨c, hc, ho⟩ := h2
      refine (integral_zero_of_neg (flip c) fun s => ?_).ge
      change ∏ d, (p.coordinate d (flip c s.val))^(e d) = _
      simp only [p.coordinate_flip hc, mul_pow, Finset.prod_mul_distrib]
      have hph : ∏ d, ((if d = c then -1 else 1 : ℂ))^(e d) = -1 := by
        rw [Finset.prod_eq_single c]
        · rw [ite_eq_left rfl, ho.neg_one_pow]
        · intro d _ hd
          rw [ite_eq_right hd, one_pow]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [hph, neg_one_mul]
      rfl
    · push Not at h1 h2
      exact integral_nonneg fun s => p.monomial_balanced h1
        h2 s

end Pairing

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
