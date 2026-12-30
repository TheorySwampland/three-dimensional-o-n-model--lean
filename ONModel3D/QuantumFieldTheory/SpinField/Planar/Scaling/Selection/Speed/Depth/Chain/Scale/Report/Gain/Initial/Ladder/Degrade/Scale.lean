module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a tile three times wider in each direction. Each of
its rows uses exactly twenty-seven child rows, in an arbitrary fixed
layout. The parent height can be chosen afresh in every group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Recovery.Letter.Piece (Row Heights Vector table)
open Recovery.Letter.Quantize.Plan (rows)

abbrev Branch := ↥(box 1)
abbrev Order (q r : ℕ) := Row q r × Branch ≃ Branch × Row q r
abbrev Coordinate (q r : ℕ) := (Branch × Row q r) × Fin 2
abbrev Data (q : ℕ) := (Branch → Heights q) × Heights q

variable {q r : ℕ} (u : Order q r) {Δ m : ℝ}

def color : (Row q r × Fin 2) × Branch ≃ Coordinate q r :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr u (Equiv.refl _))))

theorem color_apply (i : Row q r × Fin 2) (d : Branch) : color u (i,d) = (u (i.1,d),i.2) := rfl

def factor (Δ : ℝ) := (3:ℝ)^Δ / 27

def join (Δ : ℝ) (x : Branch → Vector q r) : Vector q r :=
  fun i => factor Δ * ∑ d : Branch, x (u (i.1,d)).1 ((u (i.1,d)).2,i.2)

def coefficient (Δ : ℝ) (p : Data q) (k : Coordinate q r) :=
  factor Δ * Real.sqrt (1 + (p.2 ((u.symm k.1).1.1) : ℝ)) /
    Real.sqrt (1 + (p.1 k.1.1 k.1.2.1 : ℝ))

theorem measurable_coefficient (Δ : ℝ) (k : Coordinate q r) :
    Measurable fun p => coefficient u Δ p k := by
  unfold coefficient
  fun_prop

private theorem square_le (Δ : ℝ) (p : Data q) (k : Coordinate q r) :
    coefficient u Δ p k ^ 2 ≤ factor Δ ^ 2 * 2 := by
  let a := p.2 ((u.symm k.1).1.1)
  let b := p.1 k.1.1 k.1.2.1
  have ha : (0:ℝ) < 1 + (a:ℝ) := add_pos_of_pos_of_nonneg one_pos a.property.1
  have hb : (0:ℝ) < 1 + (b:ℝ) := add_pos_of_pos_of_nonneg one_pos b.property.1
  rw [coefficient,div_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,div_le_iff₀ hb,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [a.property.2,b.property.1]) (sq_nonneg _)

theorem coefficient_bound (hΔ : Δ < 3/4) (p : Data q) (i : Row q r × Fin 2) :
    ∑ d, coefficient u Δ p (color u (i,d)) ^ 2 ≤ 1 := by
  refine (Finset.sum_le_sum fun d _ => square_le u Δ p (color u (i,d))).trans ?_
  have ha : (3:ℝ)^Δ ≤ 3 := Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
  have hp : 0 ≤ (3:ℝ)^Δ := by positivity
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,box_card,nsmul_eq_mul,factor]
  norm_num
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (add_nonneg hp (by norm_num : (0:ℝ) ≤ 3))]

def reduce (hΔ : Δ < 3/4) : Blend (Branch → Heights q) (Coordinate q r)
    (Heights q) (Row q r × Fin 2) :=
  blend (color u) (measurable_coefficient u Δ) (coefficient_bound u hΔ)

theorem reduce_sends (hm : 0 < m) (hΔ : Δ < 3/4) (x : Branch → Vector q r) :
    (reduce u hΔ).Sends (rows fun d => table q r m (x d)) (table q r m (join u Δ x)) := by
  apply sends
  intro e f i
  rw [gather,table,join,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let a := e (u (i.1,d)).1 (u (i.1,d)).2.1
  have ha : (0:ℝ) < 1 + (a:ℝ) := add_pos_of_pos_of_nonneg one_pos a.property.1
  have hb : Real.sqrt (1 + (a:ℝ)) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  simp only [color_apply,coefficient,u.symm_apply_apply,rows,table,Real.sqrt_mul hm.le]
  change factor Δ * _ / Real.sqrt (1 + (a:ℝ)) *
    (Real.sqrt m * Real.sqrt (1 + (a:ℝ)) * _) = _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
