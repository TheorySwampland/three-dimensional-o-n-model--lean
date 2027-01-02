module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The enlarged stationarity allowance is paid once by increasing the Taylor order at fixed depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price

open Filter Asymptotics Finset PowerSeries Real WordJet
open Meet (PositiveScale window depth)
open Meet.Graph (Slot Growth Control Transfer magnetic)
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {a z g : ι → ℝ} {t : ι → Table}
    {B K L c H γ : ℝ} {D : ℕ}

theorem fee_length (C E : ℝ) (n : ℕ) :
    (6*fee C E n)^(n+1) = (6*C)^(n+1) * exp (2*E) := by
  rw [fee,← mul_assoc,mul_pow,← exp_natCast_mul,Nat.cast_add,Nat.cast_one,
    mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)]

theorem pay_growth (ha : PositiveScale l a) (H : ℝ) :
    ∃ b : ℕ, ∀ᶠ i in l, exp (2*(H*window a i)) * (√(a i))^b ≤ 1 := by
  obtain ⟨b,hb⟩ := exists_nat_gt (2*H)
  have hg : ∀ᶠ i in l, 2*(H*window a i) ≤ b*window a i := by
    filter_upwards [ha.large] with i hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb.le (zero_le_one.trans hi)
  refine ⟨2*(b+1),?_⟩
  filter_upwards [ha.pos,ha.growth b hg,ha.zero.eventually_le_const (inv_pos.mpr (exp_pos b))]
    with i hi ht hh
  rw [pow_mul,sq_sqrt hi.le,pow_succ,← mul_assoc]
  exact (mul_le_mul ht hh hi.le (exp_pos _).le).trans_eq (mul_inv_cancel₀ (exp_pos _).ne')

theorem cost (ha : PositiveScale l a) (hB : 1 ≤ B)
    (hl : ∀ᶠ s in l, ((t s).legs.card:ℝ) ≤ L * window a s) (H : ℝ) :
    ∃ b : ℕ, ∀ᶠ s in l, (6*fee B (H*window a s) (t s).legs.card)^((t s).legs.card+1) *
      (√(a s))^b ≤ 1 := by
  obtain ⟨b,hb⟩ := length_cost ha hB hl
  obtain ⟨d,hd⟩ := pay_growth ha H
  refine ⟨b+d,?_⟩
  filter_upwards [hb,hd] with i hi hj
  rw [fee_length,pow_add (√(a i)) b d,mul_mul_mul_comm]
  exact (mul_le_mul hi hj (by positivity) zero_le_one).trans_eq (one_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price
end
