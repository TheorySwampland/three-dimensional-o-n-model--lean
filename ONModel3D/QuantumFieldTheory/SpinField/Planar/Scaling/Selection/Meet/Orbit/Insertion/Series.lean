module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert the exponential cost of the empty shell to a geometric
series with any polynomial weight. Only the first moment needs a
mixing estimate. The higher moments enter through interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

private theorem geometric (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n,
      Real.exp (-(c*(Geometry.scale k n:ℝ))) ≤ Real.exp c * r^n := by
  obtain ⟨D,hD⟩ := Geometry.positive k
  let a := c / ((D:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨Real.exp (-a), Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha),?_⟩
  intro n
  have h : (n:ℝ) ≤ D * ((Geometry.scale k n:ℝ)+1) := by exact_mod_cast hD n
  have h' : a*n ≤ c*((Geometry.scale k n:ℝ)+1) := by
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) hc.le
    rw [mul_comm (D:ℝ)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [h']

private theorem price_le {k n a : ℕ} (i : Fin (k+1)) {C U x : ℝ}
    (hC : 0 < C) (hx : 0 ≤ x) (hx' : x ≤ U * weight a n) :
    C * (1+(Geometry.far i n:ℝ)) + 2*x^2 ≤ (C+2*U^2) * weight (1+2*a) n := by
  have hv := weight_one (2*a) n
  have he : weight (1+2*a) n = (n+1:ℝ)*weight (2*a) n := by
    simp only [weight,pow_add,pow_one]
  have ht : weight a n ^ 2 = weight (2*a) n := by
    rw [weight,weight,← pow_mul,Nat.mul_comm a]
  rw [add_mul,he]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC.le) ?_
  · rw [add_comm 1]
    exact (add_le_add (Nat.cast_le.mpr (Geometry.ordered i n).2.2) le_rfl).trans
      (le_mul_of_one_le_right (by positivity) hv)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hx hx' 2).trans ?_) zero_le_two
  rw [mul_pow,ht]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (zero_le_one.trans hv)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) (sq_nonneg _)

theorem small_of_gap {f g h : ℕ → regular hk} {k : ℕ} (i : Fin (k+1)) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hf : Moderate f) (hg : Moderate g) (hh : Moderate h)
    (he : ∀ᶠ n in atTop, moment 1 (h n) ≤
      (C * (1+(Geometry.far i n:ℝ)) + 2 * moment 4 (f n)^2) *
        Real.exp (-(c * (Geometry.scale k n:ℝ))) * moment 2 (g n)) : Small h := by
  refine small_of_one hh fun d => ?_
  obtain ⟨r,hr,hr',hr''⟩ := geometric k hc
  obtain ⟨a,U,_,hu⟩ := hf 4 (by decide)
  obtain ⟨b,V,hV,hv⟩ := hg 2 le_rfl
  have hs := (weight_sum (d+(1+2*a)+b) hr hr').mul_left ((C+2*U^2)*Real.exp c*V)
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [he,hu,hv] with n hn hn' hm
  have hw := zero_le_one.trans (weight_one d n)
  have hm' := moment_nonneg 2 (g n)
  have h₁ := price_le i hC (moment_nonneg 4 _) hn'
  have h₂ := mul_le_mul h₁ (hr'' n) (Real.exp_pos _).le
    (mul_nonneg (by positivity) (zero_le_one.trans (weight_one ..)))
  rw [Real.norm_of_nonneg (mul_nonneg hw (moment_nonneg _ _))]
  refine (mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul h₂ hm hm'
    (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (weight_one ..)))
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.le _))))) hw).trans_eq ?_
  unfold weight
  rw [pow_add,pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
