module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Hilbert
import Mathlib.Tactic.Positivity

/-! Compare either terminal unit to the scale used in its own sphere bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}
open Recovery.Letter
open SiteData (motif motif_measurable motif_le local_motif shadow_le Budget)
variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {b : ℝ}
open Meet.Marker (mix portions)
open Meet.Calibration (normalized)
open SiteData (point unit)
open Real
variable {I : Type} {m g : ℕ} {a : I → Signal.Mark} {z : I → Point 2}
    {r₀ : Spacing} {D₀ u : I → ℝ} {ℓ B : ℝ}

def physical (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ : ℝ) (m g : ℕ)
    (a : I → Signal.Mark) (z : I → Point 2) (D₀ : I → ℝ) (r₀ : Spacing) (i : I) :=
  point μ V δ ℓ (D₀ i) (z i) r₀ (a i).2.2 (center (a i)) (scale m g (a i))

def amount [DecidableEq I] (δ ℓ : ℝ) (m g : ℕ) (a : I → Signal.Mark)
    (D₀ u : I → ℝ) (F : Finset I) (i : I) :=
  (if i ∈ F then (√(u i))⁻¹ else (D₀ i)^δ / ℓ) / (scale m g (a i))^δ

variable [DecidableEq I] (h : Placement m g a z r₀)

include h in
theorem amount_le (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hC : 1 ≤ C) (hl : 0 < ℓ) (hℓ : ℓ⁻¹ ≤ C)
    (hD : ∀ i, 0 < D₀ i ∧ D₀ i ≤ C * scale m g (a i))
    (hu : ∀ i, (√(u i))⁻¹ ≤ C*(D₀ i)^δ) (F : Finset I) (i : I) :
    |amount δ ℓ m g a D₀ u F i| ≤ C^2 := by
  have h₁ : 0 < scale m g (a i) := lt_of_lt_of_le (by norm_num) (h.large i)
  have h₂ := (hD i).1
  have h₃ : (D₀ i)^δ ≤ C*(scale m g (a i))^δ := by
    refine (rpow_le_rpow h₂.le (hD i).2 hd).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans hC) h₁.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le hC hd').trans_eq
      (rpow_one C)) (rpow_nonneg h₁.le _)
  unfold amount
  rw [abs_of_nonneg (by split <;> positivity),div_le_iff₀ (rpow_pos_of_pos h₁ _),sq,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hC))
  split
  · exact hu i
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right hℓ (rpow_nonneg h₂.le _)

theorem Placement.equality (F : Finset I) (i : I) (μ : FieldLaw 2)
    (V : Reader (A × Tag.Bits)) (δ ℓ t : ℝ) (D₀ u : I → ℝ) (hD : ∀ i, 0 < D₀ i) :
    mix F (normalized u (surface μ V m g ∘ a)) (physical μ V δ ℓ m g a z D₀ r₀) i =
      amount δ ℓ m g a D₀ u F i • (h.choose F i).read μ V δ t 0 := by
  have h₁ : 0 < scale m g (a i) := lt_of_lt_of_le (by norm_num) (h.large i)
  have h₂ := (rpow_pos_of_pos h₁ δ).ne'
  by_cases hi : i ∈ F
  · simp only [mix,amount,Placement.choose,ite_eq_left hi,Spot.read,Spot.size_zero,
      Spot.origin,ite_true,Placement.roundedSpot,SiteData.motif_unit,normalized,
      Function.comp_apply,smul_smul]
    rw [show unit.val = 1 from rfl,div_one,div_mul_cancel₀ _ h₂]
    rfl
  simp only [mix,amount,Placement.choose,ite_eq_right hi,Spot.read,Spot.size_zero,
    Spot.origin,ite_true,Placement.exactSpot,physical,point,smul_smul]
  have h₃ : 0 < D₀ i → (D₀ i / r₀.val)^δ = (D₀ i)^δ / r₀.val^δ :=
    fun hD => Real.div_rpow hD.le r₀.property.le δ
  rw [Real.div_rpow h₁.le r₀.property.le,h₃ (hD i)]
  congr 1
  rw [div_mul_div_cancel₀ h₂,div_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
