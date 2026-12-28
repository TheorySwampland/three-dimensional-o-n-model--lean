module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Interpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coefficient of grade d is a polynomial of degree at most d in
the target direction. The two radius factors exactly cancel the scale
inserted in this polynomial, including at mixed degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset PowerSeries

abbrev Form := PowerSeries (Polynomial ℝ)

def Graded (f : Form) : Prop :=
  ∀ i, (coeff i f).natDegree ≤ i

variable {f g : Form} {a : ℝ}

theorem Graded.one : Graded 1 := by
  intro i
  rw [coeff_one]
  split <;> simp

theorem Graded.mul (hf : Graded f) (hg : Graded g) : Graded (f*g) := by
  intro i
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  exact Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (hf d.1) (hg d.2)).trans_eq (mem_antidiagonal.mp hd))

theorem Graded.sub (hf : Graded f) (hg : Graded g) : Graded (f-g) := by
  intro i
  rw [map_sub]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hf i) (hg i))

/-- Restrict the source series to the scalar ray with fixed slope t. -/
def sample (t : ℝ) : Form →+* Direction := PowerSeries.map (Polynomial.evalRingHom t)

/-- Insert a in the source displacement and leave the target direction
unscaled. On a homogeneous term of bidegree (d,j) this inserts a^(d-j). -/
def pack (a : ℝ) : Form →+* Shift :=
  (rescale (C a)).comp (PowerSeries.map
    ((rescale a⁻¹).comp Polynomial.coeToPowerSeries.ringHom))

theorem coeff_sample (t : ℝ) (i : ℕ) (f : Form) :
    coeff i (sample t f) = (coeff i f).eval t := by
  rw [sample, coeff_map]
  rfl

theorem coeff_pack (a : ℝ) (i h : ℕ) (f : Form) :
    coeff h (coeff i (pack a f)) = a^i * (a⁻¹^h * (coeff i f).coeff h) := by
  rw [pack, RingHom.comp_apply, coeff_rescale, ← map_pow, coeff_C_mul, coeff_map,
    RingHom.comp_apply, coeff_rescale, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe]

theorem coeff_pack_zero (a : ℝ) (h : coeff 0 f = 1) : coeff 0 (pack a f) = 1 := by
  rw [pack, RingHom.comp_apply, coeff_rescale, coeff_map, h, map_one, pow_zero, one_mul]

theorem coeff_cost (ha : 0 < a) (k i : ℕ) (f : Form) :
    testNorm k a (coeff i (pack a f)) * |a⁻¹|^i =
      ∑ h ∈ range (k+1), |(coeff i f).coeff h| := by
  rw [testNorm, radius_eq, sum_mul]
  refine sum_congr rfl fun h _ => ?_
  simp only [coeff_pack, realNorm_eq, abs_mul, abs_pow, abs_inv, abs_of_pos ha, inv_pow]
  rw [show a^i * ((a^h)⁻¹ * |(coeff i f).coeff h|) * a^h * (a^i)⁻¹ =
    (a^i * (a^i)⁻¹) * ((a^h)⁻¹ * a^h) * |(coeff i f).coeff h| by ring,
    mul_inv_cancel₀ (pow_pos ha _).ne', inv_mul_cancel₀ (pow_pos ha _).ne', one_mul, one_mul]

theorem Graded.radius (hf : Graded f) (ha : 0 < a) (m k : ℕ) :
    WordJet.radius (testNorm k a) m a⁻¹ (pack a f) ≤
      interpolationCost m k *
        ∑ i ∈ range (m+1), WordJet.radius realNorm m 1 (sample (i:ℝ) f) := by
  rw [radius_eq]
  simp only [radius_eq realNorm m 1, coeff_cost ha, coeff_sample, realNorm_eq, abs_one, one_pow, mul_one]
  rw [sum_comm (f := fun (i j : ℕ) => |(coeff j f).eval (i:ℝ)|), mul_sum]
  exact sum_le_sum fun j hj => interpolation ((hf j).trans (mem_range_succ_iff.mp hj)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
