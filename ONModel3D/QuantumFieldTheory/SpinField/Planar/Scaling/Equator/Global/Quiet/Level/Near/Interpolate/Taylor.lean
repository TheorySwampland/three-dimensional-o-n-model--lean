module

public import Mathlib.LinearAlgebra.Vandermonde
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! Recover a linear response from eight real samples on a
longer segment. The inverse matrix is fixed once and for all,
independently of the segment length. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Interpolate

open Matrix Set
open scoped Matrix

def nodes (i : Fin 8) : ℝ := i.val / 8

def table := vandermonde nodes

def scale := 1 + ∑ i, ∑ j, |table⁻¹ i j|

theorem scale_pos : 0 < scale := add_pos_of_pos_of_nonneg one_pos
  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem nonsingular : IsUnit table.det := by
  apply isUnit_iff_ne_zero.mpr
  refine det_vandermonde_ne_zero_iff.mpr fun i j h => Fin.ext ?_
  have he : (i.val:ℝ) = j.val := by unfold nodes at h; linarith only [h]
  exact_mod_cast he

variable {B r : ℝ} {c : ℕ → ℝ}

theorem coefficient (hB : 0 ≤ B) {v : Fin 8 → ℝ} (h : ∀ j, |(table *ᵥ v) j| ≤ B)
    (i : Fin 8) : |v i| ≤ scale * B := by
  have he : table⁻¹ *ᵥ (table *ᵥ v) = v := by
    rw [mulVec_mulVec,nonsing_inv_mul _ nonsingular,one_mulVec]
  have hl : (∑ j, |table⁻¹ i j|) ≤ scale :=
    (Finset.single_le_sum (f := fun i => ∑ j, |table⁻¹ i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [← he]
  change |∑ j, table⁻¹ i j * (table *ᵥ v) j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hl hB))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))

def poly (c : ℕ → ℝ) (t : ℝ) := ∑ i ∈ Finset.range 8, t^i * c i

theorem interpolate (hr : 1 ≤ r) (hB : 0 ≤ B) (h : ∀ t ∈ Icc 0 r, |poly c t| ≤ B) :
    |c 1| * r ≤ scale * B ∧ |poly c 1 - c 0 - c 1| * r^2 ≤ 6 * (scale * B) := by
  have hr' := zero_lt_one.trans_le hr
  let v := fun i : Fin 8 => r^i.val * c i.val
  have hv (j : Fin 8) : |(table *ᵥ v) j| ≤ B := by
    have hj : nodes j ≤ 1 := by
      have hj' : (j.val:ℝ) < 8 := by exact_mod_cast j.isLt
      unfold nodes
      linarith only [hj']
    have he : (table *ᵥ v) j = poly c (nodes j*r) := by
      rw [poly,← Fin.sum_univ_eq_sum_range]
      change (∑ i : Fin 8, nodes j ^ i.val * (r^i.val * c i.val)) = ∑ i : Fin 8, (nodes j*r)^i.val * c i.val
      exact Finset.sum_congr rfl fun (i : Fin 8) _ => by
        rw [mul_pow,mul_assoc]
    rw [he]
    exact h _ ⟨mul_nonneg (by unfold nodes; positivity) hr'.le,mul_le_of_le_one_left hr'.le hj⟩
  have hh (i : ℕ) (hi : i < 8) : |c i| * r^i ≤ scale * B := by
    have hg : |r^i * c i| ≤ scale * B := coefficient hB hv ⟨i,hi⟩
    rwa [abs_mul,abs_of_pos (pow_pos hr' i),mul_comm] at hg
  refine ⟨by simpa only [pow_one] using hh 1 (by decide),?_⟩
  have he : poly c 1 - c 0 - c 1 = ∑ i ∈ Finset.range 6, c (2+i) := by
    rw [poly,show 8 = 2+6 from rfl,Finset.sum_range_add]
    simp only [one_pow,one_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg r)).trans ?_
  rw [Finset.sum_mul]
  calc _ ≤ ∑ _i ∈ Finset.range 6, scale * B := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.le_add_right 2 i))
            (abs_nonneg _)).trans (hh _ (by omega))
    _ = _ := by simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Interpolate

/-! Weighted real Taylor estimates for response numerators.
One positive and one negative exponential moment suffice. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Interpolate

open MeasureTheory Real Set

variable {L t r C : ℝ}

def remainder (n : ℕ) (r L : ℝ) := (n.factorial:ℝ)*(r/L)^n

theorem taylor (hL : 0 < L) (hr : r ≤ L) (ht : t ∈ Icc 0 r) (x : ℝ) (n : ℕ) :
    |exp (t*x) - ∑ j ∈ Finset.range n, (t*x)^j / j.factorial| ≤
      remainder n r L * exp (2*L*|x|) := by
  have he : |exp (t*x) - ∑ j ∈ Finset.range n, (t*x)^j / j.factorial| ≤
      |t*x|^n * exp |t*x| := by
    convert Complex.norm_exp_sub_sum_le_norm_mul_exp ((t*x : ℝ) : ℂ) n using 1 <;> norm_cast
  have hk : 0 ≤ t := ht.1
  have ha : |t*x| ≤ r*|x| := by rw [abs_mul,abs_of_nonneg hk]; gcongr; exact ht.2
  have hb : |t*x| ≤ L*|x| := ha.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  have hc : (L*|x|)^n ≤ exp (L*|x|) * n.factorial :=
    (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (by positivity) _)
  have h₀ := hk.trans ht.2
  refine he.trans ((mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) (exp_le_exp.mpr hb)
    (exp_pos _).le (by positivity)).trans ?_)
  rw [show r*|x| = (r/L)*(L*|x|) by field_simp,mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ (r/L)^n)) (exp_pos _).le).trans_eq ?_
  rw [remainder,show 2*L*|x| = L*|x|+L*|x| by ring,exp_add]
  ring

variable {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X Y : Ξ → ℝ}

/-- A common exponential weight, and its two basic consequences. -/
structure Moment (P : Measure Ξ) (L : ℝ) (X : Ξ → ℝ) : Prop where
  large : 1 ≤ L
  measurable : AEStronglyMeasurable X P
  integrable : Integrable (fun w => exp (4*L*|X w|)) P
  bound : (∫ w, exp (4*L*|X w|) ∂P) ≤ 6

theorem moment (hL : 1 ≤ L) (hm : AEStronglyMeasurable X P)
    (hp : Integrable (fun w => exp (4*L*X w)) P)
    (hn : Integrable (fun w => exp (-(4*L)*X w)) P)
    (hp' : (∫ w, exp (4*L*X w) ∂P) ≤ exp 1)
    (hn' : (∫ w, exp (-(4*L)*X w) ∂P) ≤ exp 1) :
    Moment P L X := by
  have hL' := zero_lt_one.trans_le hL
  have hb (w) : exp (4*L*|X w|) ≤ exp (4*L*X w) + exp (-(4*L)*X w) := by
    simpa only [abs_mul,abs_of_pos (show 0 < 4*L by positivity),neg_mul] using exp_abs_le (4*L*X w)
  have hi : Integrable (fun w => exp (4*L*|X w|)) P :=
    (hp.add hn).mono' (continuous_exp.comp_aestronglyMeasurable (hm.norm.const_mul _))
      (.of_forall fun w => (norm_of_nonneg (exp_pos _).le).trans_le (hb w))
  refine ⟨hL,hm,hi,(integral_mono hi (hp.add hn) hb).trans ?_⟩
  rw [integral_add' hp hn]
  linarith only [hp',hn',exp_one_lt_three]

theorem Moment.product (h : Moment P L X) (hC : 0 < C)
    (hm : AEStronglyMeasurable Y P) (hi : Integrable (fun w => Y w^2) P)
    (hb : (∫ w, Y w^2 ∂P) ≤ C^2) :
    Integrable (fun w => |Y w| * exp (2*L*|X w|)) P ∧
    (∫ w, |Y w| * exp (2*L*|X w|) ∂P) ≤ C * 3 := by
  have he : (fun w => exp (2*L*|X w|)^2) = (fun w => exp (4*L*|X w|)) := by
    funext w
    rw [sq,← exp_add]
    congr 1
    ring
  exact integral_mul_le (f := fun w => |Y w|) (g := fun w => exp (2*L*|X w|)) hC
    (by norm_num) hm.norm (continuous_exp.comp_aestronglyMeasurable
      (h.measurable.norm.const_mul _)) (by simpa only [sq_abs] using hi) (he.symm ▸ h.integrable)
    (by simpa only [sq_abs] using hb) (by rw [he]; linarith only [h.bound])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Interpolate
end
