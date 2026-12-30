module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Sampled
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Read the unit factor from two magnetic pairs. At the reference law
the quotient is the power of the scale ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Critical.Interaction (Kernel UnitTwoPoint)
open Mobius.Table (Kit Sound monic)

namespace Frame

private theorem leg_pair : radius ((Pi.single 0 1 : Point 2) - 0) = 1 := by
  simp [radius,Pi.single_apply]

private theorem pair_distance : radius (0 - (Pi.single 0 1 : Point 2)) = 1 :=
  (radius_flip _ _).trans leg_pair

theorem couple_plain (a b : Spacing) : Plain (couple a b) := by
  change ∀ i : Fin 2, ((couple a b).2 i).marks = 0
  intro i
  fin_cases i <;> rfl

theorem couple_legal {A B : ℝ} {a b : Spacing} (h : A*a.val + A*b.val < 1) :
    Legal A B (couple a b).2 := by
  have h₁ : Free A B (.inl (0,a,0)) (.inl (Pi.single 0 1,b,0)) := Or.inl (h.trans_eq pair_distance.symm)
  change Pairwise (fun i j : Fin 2 => Free A B ((couple a b).2 i) ((couple a b).2 j))
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h₁
  · exact h₁.symm
  · exact absurd rfl hij

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Δ : ℝ} {k : Kit κ}

theorem couple_value (hK : Mobius.Table.Symmetric K) (hp : UnitTwoPoint K Δ) (a b : Spacing) :
    Mobius.Table.value K (allLegs (fieldAt Δ) (couple a b)) = a.val^Δ * b.val^Δ := by
  let y := (Pi.single 0 1 : Point 2)
  have hn : (0 : Point 2) ≠ y := by
    intro he
    have h : radius (0 - y) = 1 := pair_distance
    rw [he,sub_self,Mobius.Table.radius_zero] at h
    exact zero_ne_one h
  have hi : Function.Injective (![0,y] : Fin 2 → Point 2) := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd he hn
    · exact absurd he hn.symm
    · rfl
  have hx : allLegs (fieldAt Δ) (couple a b) =
      (a.val^Δ * b.val^Δ) • monic ![0,0] ![0,y] := by
    unfold allLegs monic
    change (∏ i : Fin 2, if ((couple a b).2 i).marks = 0 then fieldAt Δ ((couple a b).2 i).pin else 1) = _
    rw [Fin.prod_univ_two,Fin.prod_univ_two,ite_eq_left (couple_plain a b (0 : Fin 2)),
      ite_eq_left (couple_plain a b (1 : Fin 2))]
    change (a.val^Δ • MvPolynomial.X ((0 : Fin 2),(0 : Point 2))) *
      (b.val^Δ • MvPolynomial.X ((0 : Fin 2),y)) = _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl
  rw [hx,map_smul,Mobius.Table.value_monic hK _ hi]
  erw [hp 0 0 _ _ hn,ite_eq_left rfl,
    Stress.Geometry.interaction_radius,show radius (0-y) = 1 from pair_distance,Real.one_rpow,smul_eq_mul,mul_one]

theorem finer_le (F : Frame κ) (m : ℕ) : (F.finer m).val ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le)

variable [Fintype κ]
local notation "V" => reference K Δ k F.protect F.ratio.val

theorem gaugePair_value (h : Fit F) (hs : Sound K Δ k F.protect F.ratio.val) (hp : UnitTwoPoint K Δ)
    (m : ℕ) (j : Fin 2) :
    V (F.gaugePair m j) =
      (if j = 0 then F.ends.unit else F.finer m * F.ends.unit).val^Δ * F.ends.unit.val^Δ := by
  let a := if j = 0 then F.ends.unit else F.finer m * F.ends.unit
  have ha : a.val ≤ F.ends.unit.val := by
    unfold a
    split_ifs
    · exact le_rfl
    · exact mul_le_of_le_one_left F.ends.unit.property.le (F.finer_le _)
  have hb := mul_le_mul_of_nonneg_left ha h.pos.le
  have hc : Legal F.protect F.ratio.val (F.gaugePair m j).2 :=
    couple_legal (a := a) (b := F.ends.unit) (by linarith only [h.tiny,hb])
  exact (reference_eq hc).trans (((couple_plain a F.ends.unit).plot hs hc).trans
    (couple_value (Mobius.Table.symmetric hs.conformal) hp a F.ends.unit))

variable (h : Fit F) (hs : Sound K Δ k F.protect F.ratio.val) (hp : UnitTwoPoint K Δ)
    {o : F.Tables} {m : ℕ} (hc : ∀ j, F.fee (F.gaugePair m j) ≤ F.bound)
include h hs hp hc

theorem couples_form (o : F.Tables) (j : Fin 2) :
    bounded ((F.couples o m).form V) j =
      (if j = 0 then F.ends.unit else F.finer m * F.ends.unit).val^Δ * F.ends.unit.val^Δ := by
  rw [bounded_finite]
  change Weight.trim ((Weight.diagram F.ratio.val F.cost F.ratio.property F.cost_pos).pull
    (F.gaugePair m) .of_discrete) Weight.one (fun _ => 1) F.bound j * V (F.gaugePair m j) = _
  rw [Weight.trim_one F.ratio.property F.cost_pos _ (by rw [abs_one,one_mul]; exact hc j),
    one_mul,gaugePair_value h hs hp]

theorem couples_ne (o : F.Tables) : bounded ((F.couples o m).form V) 1 ≠ 0 := by
  rw [couples_form h hs hp hc o]
  exact (mul_pos (Real.rpow_pos_of_pos (Subtype.property _) _) (Real.rpow_pos_of_pos
    F.ends.unit.property _)).ne'

theorem gauge_form (hV : Steady F.cost F.period_pos o V) (hn : bounded ((F.couples o m).form V) 1 ≠ 0) :
    bounded ((F.gauge hV m hn).form V) () = (F.period^m)^Δ := by
  rw [bounded_finite,gauge]
  erw [Symbol.through_form]
  change bounded ((F.couples o m).form V) 0 / bounded ((F.couples o m).form V) 1 = _
  rw [couples_form h hs hp hc o,couples_form h hs hp hc o,
    ite_eq_left rfl,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have hu := Real.rpow_pos_of_pos F.ends.unit.property Δ
  have hb := pow_pos F.period_pos m
  have he := Real.rpow_pos_of_pos hb Δ
  rw [spacing_mul,Real.mul_rpow (F.finer m).property.le F.ends.unit.property.le]
  change _ / (((F.period^m)⁻¹)^Δ * _ * _) = _
  rw [Real.inv_rpow hb.le]
  field_simp

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
