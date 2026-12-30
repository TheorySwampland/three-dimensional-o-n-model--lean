module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Frame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Placing a finite word at an arbitrary radius. Its leg product is a
dilation of its product in the unit frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mobius.Table (stretch)
open Stress.Geometry (radius_smul)

variable {A B ε r R : ℝ} {τ : Spacing} {p : Pattern}

namespace Pattern

/-- Separation in the reference units of a template. -/
def Clear (p : Pattern) (A : ℝ) (τ : Spacing) : Prop :=
  ∀ i j, i ≠ j → 2 * (A * τ.val) < radius (p.point i - p.point j)

theorem plain (p : Pattern) (τ : Spacing) (q : Sphere) : Plain (p.at τ q) := fun _ => rfl

theorem count_at (p : Pattern) (τ : Spacing) (q : Sphere) : count (p.at τ q).2 = 0 :=
  Finset.sum_eq_zero fun i _ => p.plain τ q i

theorem Clear.legal (h : p.Clear A τ) (q : Sphere) : Legal A B (p.at τ q).2 := by
  intro i j hij
  refine Or.inl ?_
  change A * (τ.val*q.2.val) + A * (τ.val*q.2.val) <
    radius (q.1 + q.2.val • p.point i - (q.1 + q.2.val • p.point j))
  rw [add_sub_add_left_eq_sub,← smul_sub,radius_smul q.2.property.le]
  exact (le_of_eq (by ring)).trans_lt (mul_lt_mul_of_pos_left (h _ _ hij) q.2.property)

theorem radius_at (p : Pattern) (τ t : Spacing) (i : Fin p.size) :
    radius (((p.at τ (0,t)).2 i).center - 0) = t.val * radius (p.point i) := by
  change radius ((0 : Point 2) + t.val • p.point i - 0) = _
  rw [sub_zero,zero_add,radius_smul t.property.le]

/-- The normalized word of the template. -/
def product (p : Pattern) (Δ : ℝ) (τ : Spacing) : Mobius.Table :=
  ∏ i, fieldAt Δ (p.point i,τ,p.color i)

theorem allLegs_at (p : Pattern) (Δ : ℝ) (τ t : Spacing) :
    allLegs (fieldAt Δ) (p.at τ (0,t)) = stretch Δ t.val (p.product Δ τ) := by
  rw [allLegs,product,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ite_eq_left (p.plain τ _ i)]
  change (τ.val * t.val)^Δ • MvPolynomial.X (p.color i,(0 : Point 2) + t.val • p.point i) =
    stretch Δ t.val (τ.val^Δ • MvPolynomial.X (p.color i,p.point i))
  rw [map_smul,stretch,Mobius.Table.push_X,← MvPolynomial.smul_eq_C_mul,smul_smul,
    Real.mul_rpow τ.property.le t.property.le,zero_add]

theorem allLegs_unit (p : Pattern) (Δ : ℝ) (τ : Spacing) :
    allLegs (fieldAt Δ) (p.at τ Frame.unit) = p.product Δ τ := by
  rw [allLegs,product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ite_eq_left (p.plain τ _ i)]
  change (τ.val * 1)^Δ • MvPolynomial.X (p.color i,(0 : Point 2) + (1:ℝ) • p.point i) =
    τ.val^Δ • MvPolynomial.X (p.color i,p.point i)
  rw [mul_one,one_smul,zero_add]

theorem span_inner {t : Spacing} (h : ∀ i, radius (p.point i) ≤ 1)
    (ht : t.val ≤ r) (hr : r ≤ R) (hτ : τ.val ≤ 1) (hε : ε*r ≤ τ.val * t.val) :
    Span B ε r R (p.at τ (0,t)) := by
  intro i
  refine ⟨(mul_le_of_le_one_left t.property.le hτ).trans (ht.trans hr),Or.inl ⟨?_,hε⟩⟩
  rw [← sub_zero (Item.center _),radius_at p τ t i]
  exact (mul_le_of_le_one_right t.property.le (h i)).trans ht

theorem span_outer {t : Spacing} (h : ∀ i, radius (p.point i) ≤ 4)
    (hτ : τ.val ≤ 1) (hε : ε*4 ≤ τ.val) : Span B ε r (4*t.val) (p.at τ (0,t)) := by
  intro i
  have hτ' : τ.val ≤ 4 := hτ.trans (by norm_num)
  refine ⟨mul_le_mul_of_nonneg_right hτ' t.property.le,Or.inr ⟨?_,?_⟩⟩
  · rw [← sub_zero (Item.center _),radius_at p τ t i,mul_comm t.val]
    exact mul_le_mul_of_nonneg_right (h i) t.property.le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hε t.property.le

end Pattern

theorem count_join (v w : Family) : count (join v w).2 = count v.2 + count w.2 := by
  unfold count join
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem count_ring (q : Sphere) (n : ℕ) : count (ring q n).2 = n := by
  cases n with
  | zero => exact Finset.sum_of_isEmpty (ι := Fin 0) _
  | succ n =>
    change (∑ _ : Fin 1, (n+1)) = n+1
    rw [Fin.sum_univ_one]

theorem card_ring (q : Sphere) (n : ℕ) : (ring q n).1 ≤ 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact le_rfl

/-- Template bounds in the unit frame. -/
structure Fit {κ : Type*} (F : Frame κ) : Prop where
  protect : 4096 ≤ F.protect
  ratio : F.protect^2 < F.ratio.val
  growth : 4 * Real.exp 1 ≤ F.ratio.val
  tiny : F.protect * F.ends.unit.val < 1/4
  inner : ∀ i, (F.ends.inner i).Clear F.protect F.ends.unit
  outer : ∀ i, (F.ends.outer i).Clear F.protect F.ends.unit
  low : ∀ i j, radius ((F.ends.inner i).point j) < 1/2
  high : ∀ i j, 2 < radius ((F.ends.outer i).point j) ∧ radius ((F.ends.outer i).point j) < 4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
