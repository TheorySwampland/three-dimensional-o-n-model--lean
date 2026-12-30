module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Double
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The label information of a pair of vectors is monotone under
inclusion and bounded by four times the product of the norms. Neither
state needs a positive lower bound on its mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix

open Filter MeasureTheory Set
open Level.Relative
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t : ℝ}

open Amplification (Space lift diag put put_norm put_apply inner_put_left diag_put diag_mul
  diag_star diag_mem lift_factor lift_mono decompose mem_lift)


def share (M : VonNeumannAlgebra H) (x y : H) : ℝ :=
  reading (twice M) (copy x) (direction (pair x y))

def label (M : VonNeumannAlgebra H) (x y : H) : ℝ := share M x y + share M y x

omit [CompleteSpace H] in
private theorem nonzero (hx : x ≠ 0) (y : H) : pair x y ≠ 0 := by
  have h : 0 < ‖pair x y‖^2 := by
    rw [pair_sq]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)
  exact fun hn => by simp [hn] at h

omit [CompleteSpace H] in
private theorem direction_norm (x : H) (a : H →L[ℂ] H) :
    ‖a (direction x)‖^2 = ‖a x‖^2 / ‖x‖^2 := by
  rw [direction,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    mul_pow,inv_pow,div_eq_inv_mul]

private theorem component (M : VonNeumannAlgebra H) (hx : x ≠ 0) (y : H) :
    FiniteAt (twice M) (direction (copy x)) (direction (pair x y)) ∧
      cost (twice M) (direction (copy x)) (direction (pair x y)) ≤
        -Real.log (‖x‖^2 / (‖x‖^2+‖y‖^2)) := by
  have hp := norm_pos_iff.mpr hx
  have h₀ : copy x ≠ 0 := norm_pos_iff.mp (by rw [copy,put_norm]; exact hp)
  refine relative_part (by positivity) (norm_direction h₀) (norm_direction (nonzero hx y)) ?_
  rintro _ ⟨a,ha,rfl⟩
  rw [direction_norm,direction_norm,copy,diag_put,put_norm,put_norm,diag_pair,pair_sq,pair_sq]
  have he : ‖x‖^2 / (‖x‖^2+‖y‖^2) * (‖a x‖^2 / ‖x‖^2) =
      ‖a x‖^2 / (‖x‖^2+‖y‖^2) := by field_simp
  rw [he]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

theorem share_admissible (M : VonNeumannAlgebra H) (x y : H) :
    Admissible (twice M) (copy x) (direction (pair x y)) := by
  by_cases hx : x = 0
  · rw [hx,copy,map_zero]
    exact admissible_zero _ _
  refine ⟨?_,fun _ => (component M hx y).1⟩
  rintro _ ⟨a,ha,rfl⟩ hn
  rw [direction,map_smul,diag_pair] at hn
  have hh := (smul_eq_zero.mp hn).resolve_left
    (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr (nonzero hx y)))
  have ht : a x = 0 := by
    have he := congrArg (fun z : DoubleSpace H => z 0) hh
    simpa [pair,copy,put_apply] using he
  rw [copy,diag_put,ht,map_zero]

private theorem log_bound {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a^2 * -Real.log (a^2/(a^2+b^2)) ≤ 2*a*b := by
  have ht : 0 < (a+b)/a := by positivity
  have he : (a^2+b^2)/a^2 ≤ ((a+b)/a)^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg ha.le hb]) (sq_nonneg _)
  have hi := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Nat.cast_ofNat] at hi
  rw [← Real.log_inv,inv_div]
  refine (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) zero_le_two))
      (sq_nonneg a)).trans_eq ?_
  field_simp
  ring

theorem share_bound (M : VonNeumannAlgebra H) (x y : H) :
    0 ≤ share M x y ∧ share M x y ≤ 2*‖x‖*‖y‖ := by
  by_cases hx : x = 0
  · simp [hx,share,copy,reading_zero]
  refine ⟨reading_nonneg _ _ (norm_direction (nonzero hx y)),?_⟩
  rw [share,reading,show ‖copy x‖ = ‖x‖ from put_norm _ _]
  exact (mul_le_mul_of_nonneg_left (component M hx y).2 (sq_nonneg _)).trans
    (log_bound (norm_pos_iff.mpr hx) (norm_nonneg y))

theorem label_bound (M : VonNeumannAlgebra H) (x y : H) :
    0 ≤ label M x y ∧ label M x y ≤ 4*‖x‖*‖y‖ := by
  have ha := share_bound M x y
  have hb := share_bound M y x
  exact ⟨add_nonneg ha.1 hb.1,(add_le_add ha.2 hb.2).trans_eq (by ring)⟩

theorem share_mono (h : M ≤ N) (x y : H) : share M x y ≤ share N x y := by
  by_cases hx : x = 0
  · simp [hx,share,copy,reading_zero]
  exact reading_mono (share_admissible N x y) (norm_direction (nonzero hx y)) (lift_mono _ h)

theorem label_mono (h : M ≤ N) (x y : H) : label M x y ≤ label N x y :=
  add_le_add (share_mono h x y) (share_mono h y x)

theorem share_tendsto {S : ℕ → VonNeumannAlgebra H} (hs : Matrices atTop S M) (x y : H) :
    Tendsto (fun n => share (S n) x y) atTop (𝓝 (share M x y)) := by
  by_cases hx : x = 0
  · simp only [hx,share,copy,map_zero,reading_zero]
    exact tendsto_const_nhds
  exact reading_tendsto (share_admissible M x y) (norm_direction (nonzero hx y))
    (recovers_twice hs _ _)

theorem label_tendsto {S : ℕ → VonNeumannAlgebra H} (hs : Matrices atTop S M) (x y : H) :
    Tendsto (fun n => label (S n) x y) atTop (𝓝 (label M x y)) :=
  (share_tendsto hs x y).add (share_tendsto hs y x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix
