module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Domination

/-! Split the magnetic window of an experiment into finitely many nonnegative parts. Every combination of the parts with positive coefficients is again an admissible window, and its mean marked times are quadratic forms in the coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Signed (Trial Sequence)
variable {J P : Type} [Fintype P] {S : Finset J} {t : P → ℝ} {m M : ℝ}

/-- A decomposition of the magnetic window into nonnegative parts. -/
structure Windows (A : Trial J) (P : Type) [Fintype P] where
  u : P → A.I → ℝ
  nonneg : 0 ≤ u
  sum : ∑ p, u p = A.w

def quad (Θ : P → P → ℝ) (t : P → ℝ) := ∑ p, ∑ q, t p * t q * Θ p q

namespace Windows
variable {A : Trial J} (s : Windows A P)

def blend (t : P → ℝ) := ∑ p, t p • s.u p

/-- The bridge integral of a product of marked times between two of the parts. -/
def form (S : Finset J) (p q : P) := cross A.graph (s.u p) (s.u q) (A.product S)

theorem blend_apply (t : P → ℝ) (x : A.I) : s.blend t x = ∑ p, t p * s.u p x := by
  simp [blend]

theorem blend_nonneg (ht : 0 ≤ t) : 0 ≤ s.blend t := fun x => by
  rw [blend_apply]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (ht p) (s.nonneg p x)

theorem whole (x : A.I) : ∑ p, s.u p x = A.w x := by rw [← s.sum,Finset.sum_apply]

theorem part_le (p : P) : s.u p ≤ A.w := fun x => by
  rw [← s.whole]
  exact Finset.single_le_sum (fun q _ => s.nonneg q x) (Finset.mem_univ p)

theorem blend_le (h : ∀ p, t p ≤ M) : s.blend t ≤ M • A.w := fun x => by
  rw [blend_apply,Pi.smul_apply,smul_eq_mul,← s.whole,Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h p) (s.nonneg p x)

theorem le_blend (h : ∀ p, m ≤ t p) : m • A.w ≤ s.blend t := fun x => by
  rw [blend_apply,Pi.smul_apply,smul_eq_mul,← s.whole,Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h p) (s.nonneg p x)

theorem abs_blend (h : ∀ p, |t p| ≤ M) (x : A.I) : |s.blend t x| ≤ (M • A.w) x := by
  rw [blend_apply,Pi.smul_apply,smul_eq_mul,← s.whole,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul,abs_of_nonneg (s.nonneg p x)]
  exact mul_le_mul_of_nonneg_right (h p) (s.nonneg p x)

theorem blend_line (d : P → ℝ) (x : ℝ) :
    s.blend (fun p => d p + x) = s.blend d + x • A.w := by
  funext y
  rw [blend_apply,Pi.add_apply,blend_apply,Pi.smul_apply,smul_eq_mul,← s.whole,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => add_mul ..

theorem marks_nonneg (S : Finset J) (r : A.I → ℝ) (_ : 0 ≤ r) (hr : r ≤ 1) :
    0 ≤ A.product S r := Marks.total_nonneg A.double S hr

theorem form_bound (S : Finset J) (p q : P) :
    0 ≤ s.form S p q ∧ s.form S p q ≤ A.moment 1 S :=
  cross_bound _ A.ordinary (s.part_le p) (s.part_le q) (Marks.total_cont A.W S 1)
    (marks_nonneg S)

theorem form_blend (ht : 0 ≤ t) (S : Finset J) :
    (∫ r, A.product S r ∂Marks.ensemble A.graph (s.blend t) 1) = quad (s.form S) t := by
  rw [← cross_self A.graph (s.blend_nonneg ht) (Marks.total_cont A.W S 1) (marks_nonneg S)]
  exact cross_sum A.graph t t s.u s.u ht ht s.nonneg s.nonneg fun p q =>
    crossE_top _ A.ordinary (s.part_le p) (s.part_le q) (Marks.total_cont A.W S 1)
      (marks_nonneg S)

theorem variance_blend (ht : 0 ≤ t) :
    variance A.graph (s.blend t) 1 = quad (s.form ∅) t := by
  rw [← s.form_blend ht,← family_one,← Marks.family_real _ (s.blend_nonneg ht)]
  simp [Trial.product,Marks.total]

theorem variance_lower (hm : 0 ≤ m) (h : ∀ p, m ≤ t p) :
    m^2 ≤ variance A.graph (s.blend t) 1 := by
  have he : variance A.graph (m • A.w) 1 = m^2 := by
    have hu := A.unit
    unfold variance spread at hu ⊢
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm _ m,← Finset.mul_sum]
    rw [hu]
    ring
  rw [← he]
  have hl := s.le_blend h
  have hp (a : A.I) : 0 ≤ (m • A.w) a := mul_nonneg hm (A.ordinary a)
  refine Finset.sum_le_sum fun a _ => mul_le_mul (hl a) (Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (hl b) (response_nonneg ..)) ?_ ((hp a).trans (hl a))
  exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (response_nonneg ..)

/-- The normalised combination with positive coefficients. -/
def unitBlend (t : P → ℝ) := (Real.sqrt (variance A.graph (s.blend t) 1))⁻¹ • s.blend t

theorem unitBlend_nonneg (ht : 0 ≤ t) : 0 ≤ s.unitBlend t := fun x =>
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (s.blend_nonneg ht x)

theorem unitBlend_le (hm : 0 < m) (h : ∀ p, m ≤ t p) (hM : ∀ p, t p ≤ M) :
    s.unitBlend t ≤ (m⁻¹ * M) • A.w := fun x => by
  have hv : m ≤ Real.sqrt (variance A.graph (s.blend t) 1) :=
    Real.le_sqrt_of_sq_le (s.variance_lower hm.le h)
  rw [unitBlend,Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact mul_le_mul (inv_anti₀ hm hv) (s.blend_le hM x)
    (s.blend_nonneg (fun p => hm.le.trans (h p)) x) (inv_nonneg.mpr hm.le)

theorem unitBlend_unit (hm : 0 < m) (h : ∀ p, m ≤ t p) :
    variance A.graph (s.unitBlend t) 1 = 1 := by
  have hv := (sq_pos_of_pos hm).trans_le (s.variance_lower hm.le h)
  have hs := Real.sq_sqrt hv.le
  have hr := (Real.sqrt_pos.mpr hv).ne'
  unfold unitBlend
  generalize Real.sqrt (variance A.graph (s.blend t) 1) = c at hs hr ⊢
  unfold variance spread at hs ⊢
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm _ c⁻¹,← Finset.mul_sum]
  rw [← hs]
  field_simp
end Windows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
