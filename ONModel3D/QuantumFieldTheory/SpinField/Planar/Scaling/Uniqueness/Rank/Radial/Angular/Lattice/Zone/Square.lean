module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Polynomial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Packet
import Mathlib.Tactic.Ring

/-! # Replica positivity of the weighted packet polynomial

The entire two-point table is a single signed real test. Its product
law, off the two null diagonals, contributes the arithmetic mean of
the two possible charge orientations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral
open Thermal.Infrared.Replica.Matching (charge)

variable (Z : Zone) {α : ℝ} {w : ↥Z.site → ℝ}

private def word (ξ : Probe) (p : Location) : XY.Charge Site :=
  charge ![true,false] (ξ.site ∘ two p)

private theorem four_word (ξ : Probe) (p q : Location) (b : Bool) :
    charge (signs4 b) (ξ.site ∘ four (p,q)) =
      if b then word ξ p * word ξ q else word ξ p / word ξ q := by
  cases b
  · simp [charge, word, signs4, Fin.prod_univ_four, Fin.prod_univ_two, two, four, div_eq_mul_inv]
    ac_rfl
  · simp [charge, word, signs4, Fin.prod_univ_four, Fin.prod_univ_two, two, four, mul_assoc]

private theorem four_multiplier (ξ : Probe) (p q : Location) :
    ξ.multiplier (four (p,q)) = ξ.multiplier (two p) * ξ.multiplier (two q) := by
  simp [Probe.multiplier, Fin.prod_univ_four, Fin.prod_univ_two, two, four, mul_assoc]

private def price (w : ↥Z.site → ℝ) (ξ : Probe) (p : ↥Z.site) :=
  w p * (ξ.multiplier (two p.val))^2

private theorem price_integrable (α : ℝ) (hw : Continuous w) (ξ : Probe) :
    Integrable (price Z w ξ) Z.single := by
  obtain ⟨C,hC⟩ := Z.weight_bound hw
  obtain ⟨D,hD⟩ := (Z.pair α).multiplier_bounded ξ
  have hc : Continuous (price Z w ξ) := hw.mul (((Z.pair α).multiplier_continuous ξ).pow 2)
  refine Integrable.of_bound hc.aestronglyMeasurable (C * D^2) (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, price, abs_mul, abs_pow]
  exact mul_le_mul (hC p) (pow_le_pow_left₀ (abs_nonneg _) (hD p) 2)
    (sq_nonneg _) ((abs_nonneg _).trans (hC p))

private theorem one_read (α : ℝ) (hw : Continuous w) (ξ : Probe) :
    (Z.one α hw).read ξ =
    ∫ p, price Z w ξ p • tensor (test (word ξ p.val)) (test (word ξ p.val)) ∂Z.single := by
  unfold Packet.read
  refine integral_congr_ae (.of_forall fun p => ?_)
  ext z
  change w p * ((ξ.multiplier (two p.val) * test (word ξ p.val) z.1) *
    (ξ.multiplier (two p.val) * test (word ξ p.val) z.2)) =
    (w p * (ξ.multiplier (two p.val))^2) * (test (word ξ p.val) z.1 * test (word ξ p.val) z.2)
  ring

private theorem swap_pair (F : ↥Z.site × ↥Z.site → DoubleAngle) :
    (∫ z, F z ∂Z.single.prod Z.single) = ∫ u, F (⟨u.val.1, u.property.1.1⟩,
      ⟨u.val.2, u.property.1.2⟩) ∂Z.double := by
  classical
  let G := fun u : Location × Location =>
    if h : u ∈ Z.square then F (⟨u.1,h.1⟩,⟨u.2,h.2⟩) else 0
  apply Eq.trans _ ((Z.reduce G).trans ?_)
  · refine integral_congr_ae (.of_forall fun z => ?_)
    change F z = G (z.1.val,z.2.val)
    unfold G
    rw [dite_eq_left (show (z.1.val,z.2.val) ∈ Z.square from ⟨z.1.property,z.2.property⟩)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change G u.val = _
  unfold G
  rw [dite_eq_left u.property.1]

private theorem twin_read (hl : 0 < α) (hu : α < 3/2) (hw : Continuous w) (ξ : Probe) :
    (∫ z, (price Z w ξ z.1 * price Z w ξ z.2) • combo (word ξ z.1.val) (word ξ z.2.val)
      ∂Z.single.prod Z.single) =
      (1/2:ℝ) • ((Z.twin hl hu hw true).read ξ + (Z.twin hl hu hw false).read ξ) := by
  rw [Z.swap_pair, Packet.read, Packet.read, ← integral_add
    ((Z.twin hl hu hw true).integrable_sample ξ) ((Z.twin hl hu hw false).integrable_sample ξ),
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  ext z
  obtain ⟨⟨p,q⟩,hm⟩ := u
  have hh (b : Bool) : (Z.twin hl hu hw b).sample ξ ⟨(p,q),hm⟩ =
      (w ⟨p,hm.1.1⟩ * w ⟨q,hm.1.2⟩) • tensor
        (ξ.multiplier (four (p,q)) • test (charge (signs4 b) (ξ.site ∘ four (p,q))))
        (ξ.multiplier (four (p,q)) • test (charge (signs4 (!b)) (ξ.site ∘ four (p,q)))) := rfl
  simp only [hh, combo,
    ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, tensor_apply, price,
    four_multiplier ξ p q, four_word ξ p q, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  ring

theorem square_multiplier (hl : 0 < α) (hu : α < 3/2) (hw : Continuous w) (t : ℝ) (ξ : Probe) :
    Replica.Square (Z.multiplier hl hu hw t ξ) := by
  have h := square_poly ![true,false] ((Z.pair α).sites ξ) (Z.price_integrable α hw ξ) t
  rw [multiplier, Z.one_read α hw, ← Z.twin_read hl hu hw]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone
end
