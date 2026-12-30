module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Sum.Pair

/-! Independent locations of the magnetic legs in disjoint boxes.
After combining the two lists, each corresponding pair of labels
is charged once at the common radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi)
open Heat.Sign (single)
open Length.Weak (level)

abbrev Slots (I : Type) (r : ℕ) := I → ↥(box r)

variable {β C : ℝ} {S R r : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def charges (z : I → Site) (s : I → Bool) (x : Slots I r) : Charge Site :=
  ∏ i, shifted (z i) (single (s i) (x i).val)

def fee (β C : ℝ) (x y : Slots I r) : ℝ :=
  ∏ i, C * pairCost β r (x i).val (y i).val

omit [DecidableEq I] in
theorem fee_nonneg (hβ : β ∈ Set.Ioc 0 betaChi) (hC : 0 ≤ C) (x y : Slots I r) :
    0 ≤ fee β C x y :=
  prod_nonneg fun _ _ => mul_nonneg hC (pairCost_nonneg hβ ..)

theorem fee_square : ∃ D > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r : ℕ, 2 ≤ r →
    (2*r:ℝ) * m β ≤ 1 → ∀ (C : ℝ) (I : Type) [Fintype I] [DecidableEq I],
      (∑ x : Slots I r, ∑ y : Slots I r, fee β C x y ^ 2) ≤
        (C^2 * D * ((box r).card * level β r ^ 2)^2) ^ Fintype.card I := by
  obtain ⟨D,hD,h⟩ := cost_square
  refine ⟨D,hD,fun β hβ r hr hm C I _ _ => ?_⟩
  simp only [fee,← prod_pow]
  rw [Infrared.Replica.Weight.Layout.split_pair (I := I)
    (fun x y : ↥(box r) => (C * pairCost β r x.val y.val)^2)]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  simp only [mul_pow C,← mul_sum]
  rw [mul_assoc (C^2) D]
  exact mul_le_mul_of_nonneg_left (h β hβ r hr hm) (sq_nonneg _)

theorem local_single (b : Bool) (x : ↥(box r)) : Local (single b x.val) (2*r+1) := by
  have h := (local_spin x.property).mono (show r ≤ 2*r+1 by omega)
  cases b
  · exact h.inv
  exact h

theorem single_pair (hβ : β ∈ Set.Ioc 0 betaChi) (b : Bool) (x y : ↥(box r)) :
    size β (single b x.val / single b y.val) (2*r+1) ≤ pairCost β r x.val y.val ∧
    size β (single b x.val * single b y.val) (2*r+1) ≤ pairCost β r x.val y.val := by
  cases b
  · have he (a c : Charge Site) : a⁻¹ / c⁻¹ = (a/c)⁻¹ := by
      rw [inv_div,div_eq_mul_inv,inv_inv,mul_comm,div_eq_mul_inv]
    simp only [single,Bool.false_eq_true,ite_false,he,← mul_inv,size_inv]
    exact pair_cost hβ x.property y.property
  exact pair_cost hβ x.property y.property

omit [DecidableEq I] in
theorem merged_word (hβ : β ∈ Set.Ioc 0 betaChi) (z : I → Site) (s : I → Bool)
    (x y : Slots I r) {w : Charge Site}
    (hw : w = charges z s x / charges z s y ∨ w = charges z s x * charges z s y) :
    ∃ a : I → Charge Site, w = ∏ i, shifted (z i) (a i) ∧
      (∀ i, Local (a i) (2*r+1)) ∧
      ∀ i, size β (a i) (2*r+1) ≤ pairCost β r (x i).val (y i).val := by
  rcases hw with rfl | rfl
  · refine ⟨fun i => single (s i) (x i).val / single (s i) (y i).val,?_,
      fun i => (local_single _ _).div (local_single _ _),fun i => (single_pair hβ _ _ _).1⟩
    rw [charges,charges,← prod_div_distrib]
    rfl
  refine ⟨fun i => single (s i) (x i).val * single (s i) (y i).val,?_,
    fun i => (local_single _ _).mul (local_single _ _),fun i => (single_pair hβ _ _ _).2⟩
  rw [charges,charges,← prod_mul_distrib]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
