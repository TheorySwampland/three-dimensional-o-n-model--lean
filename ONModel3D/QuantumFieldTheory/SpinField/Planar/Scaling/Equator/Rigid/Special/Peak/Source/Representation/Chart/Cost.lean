module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Package the spherical two-center seminorm in a form invariant under interchanging the two marked points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

open Cap (singular area singular_nonneg)
variable {f g : Point 2 → ℝ}

def bill (z : Point 2) (f : Point 2 → ℝ) (x : Point 2) :=
  |f x| * (singular (chord 0 x) + singular (chord z x))

def fare (z : Point 2) (f : Point 2 → ℝ) := ∫ x, bill z f x ∂area

theorem bill_pos (z : Point 2) (f : Point 2 → ℝ) (x : Point 2) : 0 ≤ bill z f x :=
  mul_nonneg (abs_nonneg _) (add_nonneg (singular_nonneg ..) (singular_nonneg ..))

theorem fare_pos (z : Point 2) (f : Point 2 → ℝ) : 0 ≤ fare z f :=
  integral_nonneg (bill_pos z f)

theorem bill_integrable (hf : Vanishes z f) : Integrable (bill z f) area := by
  obtain ⟨B,hB⟩ := hf.1.2
  refine (Cap.oscillation_integrable (hf.1.1.of_le (by simp)) hB hf.2.1 z).congr
    (.of_forall fun q => ?_)
  rw [Cap.oscillation,bill,hf.2.2,sub_zero]
  ring

theorem fare_mono (hf : Vanishes z f) (hg : Vanishes z g) (h : ∀ x, |f x| ≤ |g x|) :
    fare z f ≤ fare z g := by
  refine integral_mono (bill_integrable hf) (bill_integrable hg) fun x => ?_
  exact mul_le_mul_of_nonneg_right (h x)
    (add_nonneg (singular_nonneg ..) (singular_nonneg ..))

theorem fare_eq (z : Point 2) (f : Point 2 → ℝ) (C : ℝ) :
    sphereDensity 3 z * C * fare z f = ∫ x, |f x| * Diagonal.price C z x := by
  rw [fare,Cap.integral_area,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q => by unfold Diagonal.price bill; ring)

theorem fare_swap (hp : p ≠ 0) (he : turn p 0 = z) (h : ∀ x, x ≠ p → g (turn p x) = f x) :
    fare z g = fare z f := by
  rw [fare,fare,← Cap.integral_exchange p (bill z g)]
  refine integral_congr_ae ?_
  filter_upwards [area.ae_ne p] with x hx
  have hz := he ▸ turn_ne hp.symm
  have hu : turn p z = 0 := by rw [← he,turn_twice]
  rw [bill,bill,h x hx,← chord_turn hp.symm hx,← chord_turn hz hx,he,hu,add_comm]

def floor (R : ℝ) := (1+R^2)^3

theorem floor_pos (R : ℝ) : 0 < floor R := by unfold floor; positivity

theorem floor_cost {R : ℝ} (hx : ‖x‖ ≤ R) : 1 ≤ floor R * sphereDensity 3 x := by
  have ht := (Collision.Ring.radius_le_two_norm x).trans (mul_le_mul_of_nonneg_left hx two_pos.le)
  have hh : 1 + radius x^2 / 4 ≤ 1+R^2 := by
    linarith only [pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _) ht 2]
  have hd : 0 < 1 + radius x^2/4 := by positivity
  change 1 ≤ floor R * (1+radius x^2/4)^(-(3:ℝ))
  rw [floor,rpow_neg hd.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast,
    ← div_eq_mul_inv,one_le_div (pow_pos hd _)]
  exact pow_le_pow_left₀ hd.le hh 3

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
