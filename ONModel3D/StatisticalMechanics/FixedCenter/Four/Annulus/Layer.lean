module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Truncation
import Mathlib.Tactic

/-! Repeated halving on the clipped integral. At radius a with M a ≤ 1
the mass estimate suffices. Every extra layer costs a geometric term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r F G : X → ℝ}
    {h A M a : ℝ}

namespace Input

variable (u : Input μ r F G h A)
include u

theorem outer (ha : 0 < a) (hah : a ≤ h) :
    2/a * (∫ x in {x | r x ≤ a}, F x ∂μ) ≤ 8*A*a/h^2 * ∫ x, G x ∂μ := by
  refine (mul_le_mul_of_nonneg_left (u.disk ha hah) (by positivity : 0 ≤ 2/a)).trans_eq ?_
  have hh := u.pos
  field_simp
  ring

theorem layer (hM : 0 ≤ M) (n : ℕ) (ha : 0 < a) (hah : a ≤ h) (hn : M*a ≤ 2^n) :
    (∫ x in {x | r x ≤ a}, clipped r F M x ∂μ) ≤ 16*A*a/h^2 * ∫ x, G x ∂μ := by
  induction n generalizing a with
  | zero =>
    have hc : M ≤ 2/a := (le_div_iff₀ ha).mpr (hn.trans (by norm_num))
    have hf : 0 ≤ ∫ x in {x | r x ≤ a}, F x ∂μ :=
      integral_nonneg_of_ae (ae_restrict_of_ae u.left)
    refine (u.clipped_disk hM).trans ((mul_le_mul_of_nonneg_right hc hf).trans
      ((u.outer ha hah).trans ?_))
    have hg : 0 ≤ ∫ x, G x ∂μ := integral_nonneg_of_ae u.right
    have hA := u.nonneg
    gcongr
    norm_num
  | succ n ih =>
    have hi := ih (half_pos ha) ((half_le_self ha.le).trans hah)
      (by rw [pow_succ] at hn; linarith only [hn])
    exact (u.half_disk hM ha).trans ((add_le_add hi (u.outer ha hah)).trans_eq (by ring))

theorem clipped_bound (hM : 0 ≤ M) (ha : 0 < a) (hah : a ≤ h) :
    (∫ x in {x | r x ≤ a}, clipped r F M x ∂μ) ≤ 16*A*a/h^2 * ∫ x, G x ∂μ := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M*a) (by norm_num : (1:ℝ) < 2)
  exact u.layer hM n ha hah hn.le

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus
end
