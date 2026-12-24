module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Averages over vectors of signs and unitary frames, dimer-hit/color-wick.md,
lines 136–160. For a real quadratic form on a complex coordinate space there is
a unitary image of the sign vectors on which the form is constant, while the
average of every other form does not change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Matrix
open scoped ComplexConjugate

section Average

variable {Ω : Type*} [Fintype Ω]

/-- The uniform average over a finite type. -/
def avg (g : Ω → ℝ) : ℝ := (∑ s, g s) / Fintype.card Ω

theorem avg_add (f g : Ω → ℝ) : avg (fun s => f s + g s) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_const_mul (c : ℝ) (g : Ω → ℝ) : avg (fun s => c * g s) = c * avg g := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum {ι : Type*} (T : Finset ι) (g : ι → Ω → ℝ) :
    avg (fun s => ∑ t ∈ T, g t s) = ∑ t ∈ T, avg (g t) := by
  simp only [avg]
  rw [sum_comm, sum_div]

theorem avg_nonneg {g : Ω → ℝ} (h : ∀ s, 0 ≤ g s) : 0 ≤ avg g :=
  div_nonneg (sum_nonneg fun s _ => h s) (Nat.cast_nonneg _)

theorem avg_mono {f g : Ω → ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun s _ => h s) (Nat.cast_nonneg _)

theorem abs_avg_le (g : Ω → ℝ) : |avg g| ≤ avg fun s => |g s| := by
  rw [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  rw [avg, sum_const, nsmul_eq_mul, card_univ, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem le_card_mul_avg {g : Ω → ℝ} (h : ∀ s, 0 ≤ g s) (s : Ω) : g s ≤ Fintype.card Ω * avg g := by
  have : Nonempty Ω := ⟨s⟩
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg, mul_div_cancel₀ _ hc]
  exact single_le_sum (fun s _ => h s) (mem_univ s)

/-- The Cauchy inequality for an average. -/
theorem avg_mul_le {f g : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : avg (fun s => f s ^ 2) ≤ a ^ 2) (hg : avg (fun s => g s ^ 2) ≤ b ^ 2) :
    avg (fun s => f s * g s) ≤ a * b := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg ha hb) |>.2
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  have h1 : avg (fun s => f s * g s) ^ 2 ≤ avg (fun s => f s ^ 2) * avg fun s => g s ^ 2 := by
    simp only [avg, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h (by positivity)
  refine h1.trans ?_
  rw [mul_pow]
  exact mul_le_mul hf hg (avg_nonneg fun s => sq_nonneg _) (sq_nonneg _)

/-- The triangle inequality for the root mean square. -/
theorem sqrt_avg_add_le (f g : Ω → ℝ) : √(avg fun s => (f s + g s) ^ 2) ≤
    √(avg fun s => f s ^ 2) + √(avg fun s => g s ^ 2) := by
  have h1 := avg_nonneg (g := fun s => f s ^ 2) fun s => sq_nonneg _
  have h2 := avg_nonneg (g := fun s => g s ^ 2) fun s => sq_nonneg _
  have h3 := avg_mul_le (f := f) (g := g) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt h1).ge (Real.sq_sqrt h2).ge
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h4 : avg (fun s => (f s + g s) ^ 2) =
      avg (fun s => f s ^ 2) + 2 * avg (fun s => f s * g s) + avg fun s => g s ^ 2 := by
    rw [← avg_const_mul, ← avg_add, ← avg_add]
    congr 1
    funext s
    ring
  rw [h4, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  linarith

end Average

variable {κ : Type*}

/-- A vector of signs. -/
def sign (s : κ → ℤˣ) (k : κ) : ℝ := ((s k : ℤ) : ℝ)

theorem sign_sq (s : κ → ℤˣ) (k : κ) : sign s k * sign s k = 1 := by
  rcases Int.units_eq_one_or (s k) with h | h <;> simp [sign, h]

theorem abs_sign (s : κ → ℤˣ) (k : κ) : |sign s k| = 1 := by
  rcases Int.units_eq_one_or (s k) with h | h <;> simp [sign, h]

variable [Fintype κ] [DecidableEq κ]

/-- Two different signs are orthogonal. -/
theorem avg_sign (k l : κ) : avg (fun s : κ → ℤˣ => sign s k * sign s l) = if k = l then 1 else 0 := by
  by_cases h : k = l
  · subst h
    simp only [sign_sq, avg_const, ite_true]
  · rw [ite_eq_right h, avg]
    let e : (κ → ℤˣ) ≃ (κ → ℤˣ) := Equiv.mulRight (Function.update 1 k (-1))
    have h1 := Equiv.sum_comp e fun s : κ → ℤˣ => sign s k * sign s l
    have h2 (s : κ → ℤˣ) : sign (e s) k * sign (e s) l = -(sign s k * sign s l) := by
      simp [e, sign, Ne.symm h]
    simp only [h2, sum_neg_distrib] at h1
    have h3 : ∑ s : κ → ℤˣ, sign s k * sign s l = 0 := by linarith
    rw [h3, zero_div]

/-- Real quadratic forms on a complex coordinate space. -/
def IsForm (g : (κ → ℂ) → ℝ) : Prop :=
  ∃ M : κ → κ → ℂ, ∀ x, g x = (∑ k, ∑ l, conj (x k) * x l * M k l).re

namespace IsForm

variable {f g : (κ → ℂ) → ℝ}

omit [DecidableEq κ] in
theorem add (hf : IsForm f) (hg : IsForm g) : IsForm fun x => f x + g x := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨M', hM'⟩ := hg
  exact ⟨fun k l => M k l + M' k l, fun x => by
    simp only [hM, hM', mul_add, sum_add_distrib, Complex.add_re]⟩

omit [DecidableEq κ] in
theorem const_mul (c : ℝ) (hf : IsForm f) : IsForm fun x => c * f x := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨fun k l => c * M k l, fun x => ?_⟩
  dsimp only
  rw [hM, ← Complex.re_ofReal_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by ring

omit [DecidableEq κ] in
theorem zero : IsForm fun _ : κ → ℂ => (0:ℝ) := ⟨fun _ _ => 0, fun x => by simp⟩

omit [DecidableEq κ] in
theorem sum {ι : Type*} (T : Finset ι) {f : ι → (κ → ℂ) → ℝ} (hf : ∀ t, IsForm (f t)) :
    IsForm fun x => ∑ t ∈ T, f t x := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using zero
  | insert a T ha ih =>
    simp only [sum_insert ha]
    exact (hf a).add ih

omit [DecidableEq κ] in
theorem avg {Ω : Type*} [Fintype Ω] {f : Ω → (κ → ℂ) → ℝ} (hf : ∀ s, IsForm (f s)) :
    IsForm fun x => Predict.avg fun s => f s x := by
  have h := (sum univ hf).const_mul (Fintype.card Ω : ℝ)⁻¹
  simpa only [Predict.avg, div_eq_inv_mul] using h

omit [DecidableEq κ] in
/-- The product of a conjugate linear and a linear reading. -/
theorem mul (a b : κ → ℂ) :
    IsForm fun x => (conj (∑ k, x k * a k) * ∑ l, x l * b l).re := by
  refine ⟨fun k l => conj (a k) * b l, fun x => ?_⟩
  dsimp only
  rw [map_sum, sum_mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    rw [map_mul]
    ring

omit [DecidableEq κ] in
theorem normSq (a : κ → ℂ) : IsForm fun x => ‖∑ k, x k * a k‖ ^ 2 := by
  have h := mul a a
  have e (x : κ → ℂ) : (conj (∑ k, x k * a k) * ∑ l, x l * a l).re = ‖∑ k, x k * a k‖ ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [e] using h

end IsForm

/-- The image of the sign vectors under a matrix. -/
def frame (U : Matrix κ κ ℂ) (s : κ → ℤˣ) (k : κ) : ℂ := ∑ m, U k m * sign s m

omit [DecidableEq κ] in
/-- A sesquilinear form at a point of a frame. -/
theorem frame_form (U : Matrix κ κ ℂ) (M : κ → κ → ℂ) (s : κ → ℤˣ) :
    ∑ k, ∑ l, conj (frame U s k) * frame U s l * M k l =
      ∑ m, ∑ n, (∑ k, ∑ l, conj (U k m) * U l n * M k l) * (sign s m * sign s n : ℝ) := by
  have h (k l : κ) : conj (frame U s k) * frame U s l * M k l =
      ∑ m, ∑ n, conj (U k m) * U l n * M k l * (sign s m * sign s n : ℝ) := by
    rw [frame, frame, map_sum, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp only [h, sum_mul]
  calc _ = ∑ k, ∑ m, ∑ l, ∑ n, conj (U k m) * U l n * M k l * (sign s m * sign s n : ℝ) :=
        sum_congr rfl fun k _ => sum_comm
    _ = ∑ m, ∑ k, ∑ l, ∑ n, conj (U k m) * U l n * M k l * (sign s m * sign s n : ℝ) := sum_comm
    _ = ∑ m, ∑ k, ∑ n, ∑ l, conj (U k m) * U l n * M k l * (sign s m * sign s n : ℝ) :=
        sum_congr rfl fun m _ => sum_congr rfl fun k _ => sum_comm
    _ = _ := sum_congr rfl fun m _ => sum_comm

/-- The average of a form over a unitary frame is its trace. -/
theorem avg_frame {U : Matrix κ κ ℂ} (hU : U * star U = 1) (M : κ → κ → ℂ) :
    avg (fun s => (∑ k, ∑ l, conj (frame U s k) * frame U s l * M k l).re) = (∑ k, M k k).re := by
  have h1 (s : κ → ℤˣ) : (∑ k, ∑ l, conj (frame U s k) * frame U s l * M k l).re =
      ∑ m, ∑ n, (∑ k, ∑ l, conj (U k m) * U l n * M k l).re * (sign s m * sign s n) := by
    rw [frame_form]
    simp only [Complex.re_sum, Complex.re_mul_ofReal]
  simp only [h1, avg_sum, avg_const_mul, avg_sign]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [← Complex.re_sum]
  congr 1
  rw [sum_comm]
  have h2 (k l : κ) : ∑ m, conj (U k m) * U l m = if l = k then 1 else 0 := by
    have := congrFun (congrFun hU l) k
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
    rw [← this]
    exact sum_congr rfl fun m _ => mul_comm _ _
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, h2, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

theorem frame_one (s : κ → ℤˣ) : frame 1 s = fun k => (sign s k : ℂ) := by
  funext k
  simp [frame, Matrix.one_apply]

/-- A form has the same average over all unitary frames. -/
theorem avg_frame_eq {U : Matrix κ κ ℂ} (hU : U * star U = 1) {g : (κ → ℂ) → ℝ} (hg : IsForm g) :
    avg (fun s => g (frame U s)) = avg fun s : κ → ℤˣ => g fun k => sign s k := by
  obtain ⟨M, hM⟩ := hg
  have h3 := avg_frame hU M
  have h4 := avg_frame (U := 1) (by simp) M
  simp only [← hM, frame_one] at h3 h4
  rw [h3, h4]

theorem norm_frame_le {U : Matrix κ κ ℂ} (hU : U * star U = 1) (s : κ → ℤˣ) (k : κ) :
    ‖frame U s k‖ ≤ Fintype.card κ := by
  have h (m : κ) : ‖U k m‖ ≤ 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hU k) k)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.re_sum,
      Complex.one_re] at h1
    have h2 (m : κ) : (U k m * star (U k m)).re = ‖U k m‖ ^ 2 := by
      change (U k m * conj (U k m)).re = _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [h2] at h1
    have h3 := single_le_sum (f := fun m => ‖U k m‖ ^ 2) (fun m _ => sq_nonneg _) (mem_univ m)
    rw [h1] at h3
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h3
  refine (norm_sum_le_of_le _ fun m _ => ?_).trans_eq (by simp : ∑ _m : κ, (1:ℝ) = _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sign, mul_one]
  exact h m

/-- One form is constant on a suitable frame. -/
theorem exists_frame {g : (κ → ℂ) → ℝ} (hg : IsForm g) : ∃ U : Matrix κ κ ℂ, U * star U = 1 ∧
    ∀ s, g (frame U s) = avg fun s : κ → ℤˣ => g fun k => sign s k := by
  obtain ⟨M, hM⟩ := hg
  let H : Matrix κ κ ℂ := fun k l => (M k l + conj (M l k)) / 2
  have hH : H.IsHermitian := by
    ext k l
    change conj ((M l k + conj (M k l)) / 2) = (M k l + conj (M l k)) / 2
    rw [map_div₀, map_add, Complex.conj_conj, add_comm, Complex.conj_ofNat]
  have h1 (x : κ → ℂ) : g x = (∑ k, ∑ l, conj (x k) * x l * H k l).re := by
    have e : ∑ k, ∑ l, conj (x k) * x l * H k l = (∑ k, ∑ l, conj (x k) * x l * M k l +
        conj (∑ k, ∑ l, conj (x k) * x l * M k l)) / 2 := by
      have e1 : conj (∑ k, ∑ l, conj (x k) * x l * M k l) =
          ∑ k, ∑ l, conj (x k) * x l * conj (M l k) := by
        rw [sum_comm]
        simp only [map_sum, map_mul, Complex.conj_conj]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
      rw [e1, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun l _ => by simp only [H]; ring
    rw [hM, e, Complex.add_conj]
    simp
  let U : Matrix κ κ ℂ := hH.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hD : star U * H * U = Matrix.diagonal fun k => (hH.eigenvalues k : ℂ) :=
    (Unitary.conjStarAlgAut_star_apply hH.eigenvectorUnitary H).symm.trans
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have h2 (s : κ → ℤˣ) : g (frame U s) = ∑ k, hH.eigenvalues k := by
    rw [h1]
    have e : ∑ k, ∑ l, conj (frame U s k) * frame U s l * H k l =
        ∑ m, ∑ n, (star U * H * U) m n * (sign s m * sign s n : ℝ) := by
      rw [frame_form]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => congrArg (· * _) ?_
      simp only [Matrix.mul_apply, Matrix.star_apply, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      change _ = conj (U k m) * H k l * U l n
      ring
    rw [e, hD]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, sign_sq,
      Complex.ofReal_one, mul_one, Complex.re_sum, Complex.ofReal_re]
  refine ⟨U, hU, fun s => ?_⟩
  have h3 := avg_frame hU H
  have h4 := avg_frame (U := 1) (by simp) H
  simp only [← h1, h2, avg_const, frame_one] at h3 h4
  rw [h2, h3, h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
