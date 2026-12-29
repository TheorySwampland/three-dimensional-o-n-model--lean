module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Row.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize the common finite site row to a subprobability.
The same kernel estimate works before the dyadic level is chosen. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial)
open QFTInfra.Foundation QFTInfra.CFT
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (twoPoint_nonneg twoPoint_neg)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {J : ℝ}

theorem unit_mass (s a : Spacing) (hJ : 0 < J) (ha : a.val ≤ s.val) :
    (∀ x, 0 ≤ unitWeight s a J x) ∧ (∑ x, unitWeight s a J x) ≤ 1 := by
  have ha' : 0 < a.val := a.property
  have hs : 0 < s.val := s.property
  refine ⟨fun _ => by unfold unitWeight; positivity,?_⟩
  unfold unitWeight
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,boxAt,Pressure.box_card]
  push_cast
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  rw [← mul_div_assoc,div_le_iff₀ hs]
  have he := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ J*s.val/a.val)).le ha'.le
  rw [add_mul,div_mul_cancel₀ _ ha'.ne'] at he
  linarith

theorem row (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
    (hJ : 0 < J) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ∀ᶠ i in atTop,
      let s := clock j
      let a := reciprocal (u i) (h.pos i)
      let b := (scale ν S f Q hh a).val * s.val ^ dimension f Q
      let w := unitWeight s a J
      (∀ x, 0 ≤ w x) ∧ (∑ x, w x) ≤ 1 ∧ Thermal.Infrared.Replica.Cycle.Row w
        (fun x y => 1 + b*b*twoPoint ν (x.val-y.val)) B := by
  obtain ⟨D,hD,hb⟩ := moment hν hS hf hw h hh hJ
  refine ⟨1+D,by positivity,fun j => ?_⟩
  filter_upwards [hb j,(vanishing_reciprocal h.strict h.pos).eventually_le_const
    (clock j).property] with i hi ha
  let s := clock j
  let a := reciprocal (u i) (h.pos i)
  let b := (scale ν S f Q hh a).val * s.val ^ dimension f Q
  have hm := unit_mass s a hJ ha
  refine ⟨hm.1,hm.2,by positivity,?_,?_⟩
  · intro x y
    refine ⟨add_nonneg zero_le_one (mul_nonneg (mul_self_nonneg _) (twoPoint_nonneg hν _)),?_⟩
    rw [← twoPoint_neg hν (x.val-y.val),neg_sub]
  intro x
  let g (y : Site) := (1+b*b*twoPoint ν (x.val-y))^(4/3:ℝ)
  have ht : (∑ y ∈ boxAt s a J, (a.val/s.val)^3 * g y) ≤ D := hi x.val
  refine le_trans ?_ (show D ≤ (1+D)^(4/3:ℝ) from
    (le_add_of_nonneg_left zero_le_one).trans
      (Real.self_le_rpow_of_one_le (le_add_of_nonneg_right hD.le) (by norm_num)))
  have hp : 1 ≤ (2*J+3)^3 := one_le_pow₀ (by linarith)
  apply le_trans _ (div_le_self hD.le hp)
  change (∑ y : boxAt s a J, (a.val/s.val)^3/(2*J+3)^3 * g y.val) ≤ _
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right ((Finset.sum_coe_sort (boxAt s a J)
    (fun y => (a.val/s.val)^3 * g y)).trans_le ht) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
