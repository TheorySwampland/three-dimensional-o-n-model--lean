module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Test

/-! One bridge between two different end windows, read at its terminal radii. The reading is additive in both windows, and enlarging a window by a constant costs its square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set Marks
open scoped ENNReal
variable {I E P : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype P]
  {g : Graph I E} {a b v w : I → ℝ} {f : (I → ℝ) → ℝ} {F : Reading I} {C : ℝ}

def crossE (g : Graph I E) (a b : I → ℝ) (F : Reading I) :=
  act (mix g a b) (fun r => Z g r * F r) 1 / Z g 1

/-- The unnormalised bridge integral from the window a to the window b. -/
def cross (g : Graph I E) (a b : I → ℝ) (f : (I → ℝ) → ℝ) :=
  (crossE g a b (fun r => ENNReal.ofReal (f r))).toReal

theorem crossE_self (g : Graph I E) (hw : 0 ≤ w) (hc : Continuous f)
    (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) :
    crossE g w w (fun r => ENNReal.ofReal (f r)) = ENNReal.ofReal (∫ r, f r ∂ensemble g w 1) :=
  (Marks.integral_eq g hw 1 hc hn).symm

theorem cross_self (g : Graph I E) (hw : 0 ≤ w) (hc : Continuous f)
    (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) : cross g w w f = ∫ r, f r ∂ensemble g w 1 := by
  rw [cross,crossE_self g hw hc hn,ENNReal.toReal_ofReal (Marks.integral_nonneg g w 1 hn)]

theorem mix_mono (g : Graph I E) (ha : a ≤ v) (hb : b ≤ w) : mix g a b ≤ mix g v w := by
  intro u
  exact Finset.sum_le_sum fun x _ => mul_le_mul' (ENNReal.ofReal_le_ofReal (ha x))
    (Finset.sum_le_sum fun y _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb y)) _)

theorem crossE_mono (g : Graph I E) (ha : a ≤ v) (hb : b ≤ w) (F : Reading I) :
    crossE g a b F ≤ crossE g v w F :=
  ENNReal.div_le_div_right (act_mono (mix_mono g ha hb) zero_le_one le_rfl fun _ _ _ => le_rfl) _

theorem mix_sum (g : Graph I E) (t s : P → ℝ) (u h : P → I → ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (l : List I) :
    mix g (∑ p, t p • u p) (∑ q, s q • h q) l =
      ∑ p, ∑ q, ENNReal.ofReal (t p) * ENNReal.ofReal (s q) * mix g (u p) (h q) l := by
  have he (t : P → ℝ) (u : P → I → ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (x : I) :
      ENNReal.ofReal ((∑ p, t p • u p) x) = ∑ p, ENNReal.ofReal (t p) * ENNReal.ofReal (u p x) := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (ht p) (hu p x)]
    exact Finset.sum_congr rfl fun p _ => ENNReal.ofReal_mul (ht p)
  have hl (x : I) : (∑ y, ENNReal.ofReal ((∑ q, s q • h q) y) * bare g x y l) =
      ∑ q, ENNReal.ofReal (s q) * ∑ y, ENNReal.ofReal (h q y) * bare g x y l := by
    simp only [he s h hs hh,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun y _ => mul_assoc ..
  unfold mix
  simp only [he t u ht hu,hl,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem crossE_sum (g : Graph I E) (t s : P → ℝ) (u h : P → I → ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (F : Reading I) :
    crossE g (∑ p, t p • u p) (∑ q, s q • h q) F =
      ∑ p, ∑ q, ENNReal.ofReal (t p) * ENNReal.ofReal (s q) * crossE g (u p) (h q) F := by
  unfold crossE act
  simp_rw [mix_sum g t s u h ht hs hu hh,Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  simp_rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,mul_assoc,ENNReal.tsum_mul_left,
    div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem cross_sum (g : Graph I E) (t s : P → ℝ) (u h : P → I → ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hf : ∀ p q, crossE g (u p) (h q) (fun r => ENNReal.ofReal (f r)) ≠ ∞) :
    cross g (∑ p, t p • u p) (∑ q, s q • h q) f =
      ∑ p, ∑ q, t p * s q * cross g (u p) (h q) f := by
  have hm (p q) := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := t p)) (ENNReal.ofReal_ne_top (r := s q))) (hf p q)
  rw [cross,crossE_sum g t s u h ht hs hu hh,
    ENNReal.toReal_sum fun p _ => ENNReal.sum_ne_top.mpr fun q _ => hm p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_sum fun q _ => hm p q]
  exact Finset.sum_congr rfl fun q _ => by
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (ht p),
      ENNReal.toReal_ofReal (hs q),cross]

theorem crossE_smul (g : Graph I E) (hC : 0 ≤ C) (hw : 0 ≤ w) (F : Reading I) :
    crossE g (C • w) (C • w) F = ENNReal.ofReal (C^2) * crossE g w w F := by
  have h := crossE_sum g (fun _ : Unit => C) (fun _ => C) (fun _ => w) (fun _ => w)
    (fun _ => hC) (fun _ => hC) (fun _ => hw) (fun _ => hw) F
  simpa only [Finset.univ_unique,Finset.sum_singleton,← ENNReal.ofReal_mul hC,← pow_two] using h

/-- A window below a multiple of another one has a smaller one chain measure. -/
theorem ensemble_le (g : Graph I E) (hv : 0 ≤ v) (hw : 0 ≤ w) (hC : 0 ≤ C) (h : v ≤ C • w)
    (hc : Continuous f) (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) :
    (∫ r, f r ∂ensemble g v 1) ≤ C^2 * ∫ r, f r ∂ensemble g w 1 := by
  have hi := Marks.integral_nonneg g w 1 hn
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg C) hi),
    ENNReal.ofReal_mul (sq_nonneg C),← crossE_self g hv hc hn,← crossE_self g hw hc hn,
    ← crossE_smul g hC hw]
  exact crossE_mono g h h _

theorem crossE_top (g : Graph I E) (hw : 0 ≤ w) (ha : a ≤ w) (hb : b ≤ w) (hc : Continuous f)
    (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) : crossE g a b (fun r => ENNReal.ofReal (f r)) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [crossE_self g hw hc hn]; exact ENNReal.ofReal_ne_top)
    (crossE_mono g ha hb _)

theorem cross_bound (g : Graph I E) (hw : 0 ≤ w) (ha : a ≤ w) (hb : b ≤ w) (hc : Continuous f)
    (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) :
    0 ≤ cross g a b f ∧ cross g a b f ≤ ∫ r, f r ∂ensemble g w 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  rw [← cross_self g hw hc hn]
  exact ENNReal.toReal_mono (crossE_top g hw le_rfl le_rfl hc hn) (crossE_mono g ha hb _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
