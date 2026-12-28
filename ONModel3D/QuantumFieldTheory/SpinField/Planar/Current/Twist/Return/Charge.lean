module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Read
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Step

/-! Unnormalized Fourier coefficients with signed integer labels.
The squared radii can vanish, even at an insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram
open NonGaussian.Bridge Sector
open XY (evaluation coefficient)
open XY.Current (ratePower monomial)

variable {V E : Type} [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)

abbrev mark (A : V → ℤ) : XY.Charge V := XY.Current.integerCharge A

def value (A : V → ℤ) (q : V → ℝ) : ℝ := coefficient g.charge (g.weaken q) (mark A)

theorem continuous_value (A : V → ℤ) : Continuous (value g A) := continuous_coefficient _ _

theorem value_nonneg (A : V → ℤ) (q : V → ℝ) : 0 ≤ value g A q :=
  XY.coefficient_nonneg _ (g.weaken_nonneg _) _

theorem value_le (A : V → ℤ) (q : V → ℝ) : value g A q ≤ vacuum g q := by
  have hu := XY.Current.fourier_le_one g.charge (g.weaken q) (mark A)
  change value g A q / vacuum g q ≤ 1 at hu
  rw [div_le_iff₀ (vacuum_pos g q),one_mul] at hu
  exact hu

theorem mark_neg (A : V → ℤ) : mark (-A) = (mark A)⁻¹ := by
  simp only [mark,XY.Current.integerCharge,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

theorem value_neg (A : V → ℤ) (q : V → ℝ) : value g (-A) q = value g A q := by
  have he := XY.Current.fourier_inv g.charge (g.weaken q) (mark A)
  rw [XY.fourier,XY.fourier] at he
  rw [value,mark_neg]
  exact (div_left_inj₀ (vacuum_pos g q).ne').mp he

theorem legs (p n : V → ℕ) (A : V → ℤ)
    (h : ∀ x, (p x : ℤ) - n x = A x) :
    monomial evaluation p / monomial evaluation n = mark A := by
  rw [monomial,monomial,← Finset.prod_div_distrib,mark,XY.Current.integerCharge]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← h,zpow_natCast_sub_natCast]

variable [DecidableEq V]

def unit (x : V) : V → ℤ := Pi.single x 1

def tag (x : V) : V → ℕ := Pi.single x 1

omit [Fintype V] in
theorem tag_cast (x y : V) : (tag x y : ℤ) = unit x y := by
  simp [tag,unit,Pi.single_apply]

theorem tagged_product {p n : V → ℕ} {A : V → ℤ}
    (h : ∀ x, (p x : ℤ) - n x = A x) (x y : V) (q : V → ℝ) :
    tagged g q (p + tag y) (n + tag x) =
      ratePower (Real.sqrt ∘ q) (p+n) *
        (Real.sqrt (q x) * Real.sqrt (q y) * value g (A - unit x + unit y) q) := by
  have he (z : V) : ((p + tag y) z : ℤ) - ((n + tag x) z : ℤ) = (A - unit x + unit y) z := by
    simp only [Pi.add_apply,Pi.sub_apply,Nat.cast_add,tag_cast,← h]
    abel
  rw [tagged,legs _ _ _ he,ratePower_add,ratePower_add,ratePower_add,value]
  unfold tag
  simp only [XY.Current.ratePower_single,Function.comp_apply]
  ring

theorem tagged_diagonal {p n : V → ℕ} {A : V → ℤ}
    (h : ∀ x, (p x : ℤ) - n x = A x) (x : V) {q : V → ℝ} (hq : 0 ≤ q x) :
    tagged g q (p + tag x) (n + tag x) =
      ratePower (Real.sqrt ∘ q) (p+n) * (q x * value g A q) := by
  rw [tagged_product g h,sub_add_cancel,Real.mul_self_sqrt hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
