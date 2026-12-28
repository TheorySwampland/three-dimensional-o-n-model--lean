module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Flatten.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Flatten.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Bias
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Mean
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The principal value on the two edges is the usual absolutely
integrable derivative-compensated jump. The odd tangent cancels on
the diameter, and the residual affine drift cancels between edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set

def mode (F : ℝ → ℝ) (s v : ℝ) := F (s + v) - F s - 3 * v

def lowerShift (c u : ℝ) := vertex c (flat u)

def upperMode (F : ℝ → ℝ) (s c r : ℝ) := mode F s (top c r)

def doubleMode (F : ℝ → ℝ) (s c y : ℝ) :=
  mode F s (vertex c y) + mode F s (vertex c (-1-y))

variable {F R G : ℝ → ℝ} {s c b : ℝ}

theorem mode_split (F : ℝ → ℝ) (s v : ℝ) :
    mode F s v = jump F s v + (deriv F s - 3) * v := by
  unfold mode jump
  ring

private theorem full_jump (hf : Density F) (s c : ℝ) :
    Integrable (fun y => jump F s (vertex c y)) :=
  (measurePreserving_add_left volume c).integrable_comp_of_integrable (fixed_integrable hf s c)

theorem upper_mode_integrable (hf : Density F) (s c : ℝ) :
    IntegrableOn (upperMode F s c) (Ioo 0 1) := by
  have hi := (volume.measurePreserving_sub_left c).integrable_comp_of_integrable
    (fixed_integrable hf s c)
  refine (hi.integrableOn.add ((top_integrable c).const_mul (deriv F s - 3))).congr_fun
    (fun r _ => (mode_split F s (top c r)).symm) measurableSet_Ioo

theorem double_mode_integrable (hf : Density F) (s : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (doubleMode F s c) (Ioi 0) := by
  have hi := full_jump hf s c
  have hj := (volume.measurePreserving_sub_left (-1 : ℝ)).integrable_comp_of_integrable hi
  refine ((hi.add hj).integrableOn.add ((reflected_integrable hc).const_mul
    (deriv F s - 3))).congr_fun ?_ measurableSet_Ioi
  intro y _
  simp only [Pi.add_apply, Function.comp_apply, doubleMode, mode_split, reflected]
  ring

theorem mode_balance (hf : Density F) (s : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ y in Ioi (0 : ℝ), doubleMode F s c y) + (∫ r in Ioo (0 : ℝ) 1, upperMode F s c r) =
      bias F s c := by
  let g := fun y => jump F s (vertex c y)
  have hi : Integrable g := full_jump hf s c
  have hj : Integrable (fun y => g (-1 - y)) :=
    (volume.measurePreserving_sub_left (-1 : ℝ)).integrable_comp_of_integrable hi
  have hk : Integrable (fun y => g (-y)) := (volume.measurePreserving_neg).integrable_comp_of_integrable hi
  have hl : doubleMode F s c =
      fun y => g y + g (-1-y) + (deriv F s - 3) * reflected c y := by
    funext y
    simp only [doubleMode, mode_split, reflected, g]
    ring
  have hr : upperMode F s c = fun r => g (-r) + (deriv F s - 3) * top c r := by
    funext r
    simp only [upperMode, mode_split, g, top, vertex, sub_eq_add_neg]
  have hT : (∫ y, g y) = bias F s c :=
    integral_add_left_eq_self (fun x => jump F s (shift c x)) c
  have hsum : Integrable (fun y => g y + g (-1-y)) := hi.add hj
  rw [hl, hr]
  dsimp only
  rw [integral_add hsum.integrableOn ((reflected_integrable hc).const_mul _),
    integral_add hk.integrableOn ((top_integrable c).const_mul _), integral_const_mul,
    integral_const_mul, ← hT, full_integral hi, reflected_integral hc, top_integral]
  ring

/-- R is the second-order quotient with a common tangent removed. Its
value at zero does not affect the result. -/
theorem diameter_mode
    (hi : IntegrableOn (fun u => baseWeight u * R u) (Ioo (-1) 1))
    (h : ∀ u ∈ Ioo (-1 : ℝ) 1, u ≠ 0 → u ^ 2 * R u = mode F s (lowerShift c u) - b * u) :
    (∫ u in Ioo (-1 : ℝ) 1, baseWeight u * R u) =
      ∫ y in Ioi (0 : ℝ), doubleMode F s c y := by
  rw [diameter_sum hi, flat_integral]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hn : u ≠ 0 := hu.1.ne'
  have hp := h u ⟨(by norm_num : (-1 : ℝ) < 0).trans hu.1, hu.2⟩ hn
  have hm := h (-u) ⟨neg_lt_neg hu.2, by linarith [hu.1]⟩ (neg_ne_zero.mpr hn)
  rw [lowerShift] at hp
  rw [lowerShift, flat_reflect hn] at hm
  dsimp only [doubleMode, baseWeight]
  rw [show mode F s (vertex c (flat u)) = u ^ 2 * R u + b * u by linarith only [hp],
    show mode F s (vertex c (-1 - flat u)) = (-u) ^ 2 * R (-u) + b * (-u) by linarith only [hm]]
  field_simp
  ring

theorem mode_cost (hf : Density F) (hc : c ∈ Icc (0 : ℝ) 1)
    (hi : IntegrableOn (fun u => baseWeight u * R u) (Ioo (-1) 1))
    (h : ∀ u ∈ Ioo (-1 : ℝ) 1, u ≠ 0 → u ^ 2 * R u = mode F s (lowerShift c u) - b * u)
    (ht : ∀ r ∈ Ioo (0 : ℝ) 1, r ≠ c → G r = upperMode F s c r) :
    cost R G = bias F s c := by
  have he : G =ᵐ[volume.restrict (Ioo 0 1)] upperMode F s c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume c)]
      with r hr hn using ht r hr hn
  rw [cost, diameter_mode hi h, integral_congr_ae he, mode_balance hf s hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
