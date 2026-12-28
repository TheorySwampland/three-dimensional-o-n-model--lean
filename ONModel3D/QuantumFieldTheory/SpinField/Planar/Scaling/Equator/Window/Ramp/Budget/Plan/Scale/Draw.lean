module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Coverage
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A history that does not inspect a remaining position can be held
fixed while that position is averaged. This uses the exact public law,
including the separate draw of the retained block set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Finset MeasureTheory ProbabilityTheory Budget.Geometry

variable {r k l R : ℕ} {B : Finset Site} {N d β : ℝ}

def redraw (b : ↥B) (ω : Sample k B) (q : ↥(choices k b)) : Sample k B :=
  (ω.1,Function.update ω.2 b q)

def Unseen (k : ℕ) (S : Finset ↥B) (H : Sample k B → ℝ) : Prop :=
  ∀ b ∈ S, ∀ ω q, H (redraw b ω q) = H ω

theorem redraw_self (b : ↥B) (ω : Sample k B) (q : ↥(choices k b)) :
    (redraw b ω q).2 b = q := Function.update_self ..

theorem redraw_other {b i : ↥B} (hi : i ≠ b) (ω : Sample k B) (q : ↥(choices k b)) :
    (redraw b ω q).2 i = ω.2 i := Function.update_of_ne hi ..

private def exchange (k : ℕ) (b : ↥B) :
    Equiv.Perm (Sample k B × ↥(choices k b)) where
  toFun p := (redraw b p.1 p.2,p.1.2 b)
  invFun p := (redraw b p.1 p.2,p.1.2 b)
  left_inv := by rintro ⟨⟨T,ω⟩,q⟩; simp [redraw]
  right_inv := by rintro ⟨⟨T,ω⟩,q⟩; simp [redraw]

private theorem average_law (hk : 0 < k) (H : Sample k B → ℝ) :
    (∫ ω, H ω ∂(Geometry.law hk B).toMeasure) =
      (∑ ω, H ω) / (Fintype.card (Sample k B) : ℝ) := by
  rw [integral_fintype .of_finite]
  have hw (ω : Sample k B) : (Geometry.law hk B).toMeasure.real {ω} =
      (Fintype.card (Sample k B) : ℝ)⁻¹ := by
    change (uniformOn Set.univ {ω}).toReal = _
    rw [uniformOn_univ,Measure.count_singleton,ENNReal.toReal_div,
      ENNReal.toReal_one,ENNReal.toReal_natCast,one_div]
  simp only [hw,smul_eq_mul,← mul_sum,div_eq_inv_mul]

theorem draw_average (hk : 0 < k) (b : ↥B) (H : Sample k B → ℝ)
    (hh : ∀ ω q, H (redraw b ω q) = H ω) (F : Site → ℝ) :
    (∫ ω, H ω * F (ω.2 b).val ∂(Geometry.law hk B).toMeasure) =
      (∫ ω, H ω ∂(Geometry.law hk B).toMeasure) * ((∑ q ∈ choices k b, F q) / (choices k b).card) := by
  have ht := Equiv.sum_comp (exchange k b) (fun p => H p.1 * F p.2.val)
  conv_lhs at ht => rw [Fintype.sum_prod_type]
  conv_rhs at ht => rw [Fintype.sum_prod_type]
  change (∑ ω, ∑ q : ↥(choices k b), H (redraw b ω q) * F (ω.2 b).val) =
    ∑ ω, ∑ q : ↥(choices k b), H ω * F q.val at ht
  simp only [hh,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_sum] at ht
  rw [← sum_mul,sum_coe_sort (choices k b) F] at ht
  have hp : 0 < ((choices k b).card:ℝ) := Nat.cast_pos.mpr (choices_nonempty hk b).card_pos
  rw [average_law,average_law,← mul_div_assoc,div_mul_eq_mul_div,← ht]
  field_simp

theorem average_unseen (hk : 0 < k) {S : Finset ↥B} {H : Sample k B → ℝ}
    (hh : Unseen k S H) (r l : ℕ) (x : Site) :
    (∫ ω, H ω * ((∑ b ∈ S, windowMass (location r ω b) l x) / (S.card:ℝ))
      ∂(Geometry.law hk B).toMeasure) = (∫ ω, H ω ∂(Geometry.law hk B).toMeasure) * averageMass r k l S x := by
  simp_rw [averageMass,← mul_div_assoc,mul_sum]
  rw [integral_div,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  congr 1
  exact sum_congr rfl fun b hb => draw_average hk b H (hh b hb)
    (fun q => windowMass (corner r q) l x)

theorem coverage_unseen (a : Size R r N d β) (hl : r ≤ l)
    {S : Finset ↥B} {H : Sample (side N d) B → ℝ}
    (hh : Unseen (side N d) S H) (hp : ∀ ω, 0 ≤ H ω) (x : Site) :
    (∫ ω, H ω * ((∑ b ∈ S, windowMass (location r ω b) l x) / (S.card:ℝ))
      ∂(Geometry.law a.side_pos B).toMeasure) ≤
      (∫ ω, H ω ∂(Geometry.law a.side_pos B).toMeasure) * (512000 * N^d / ((S.card:ℝ) * R^3)) := by
  rw [average_unseen a.side_pos hh]
  exact mul_le_mul_of_nonneg_left (coverage a hl S x) (integral_nonneg hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
