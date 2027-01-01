module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Diameter
import Mathlib.Tactic.NormNum

/-! A single geometric price covers the whole arrangement even if only some of its legs are used in the comparison. -/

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

def expense [Fintype I] (z : I → Point 2) (R : I → ℝ) : ℝ :=
  Fintype.card I + Network.Volume.omega z R (Network.Volume.diameter z R)

def cost [Fintype I] (m g : ℕ) (a : I → Signal.Mark) :=
  expense (center ∘ a) (scale m g ∘ a)

def Priced (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ : ℝ) (m g : ℕ)
    (C B : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (a : I → Signal.Mark)
    (z : I → Point 2) (D₀ u : I → ℝ) (r₀ : Spacing),
    Placement m g a z r₀ →
    (∀ i, 0 < D₀ i ∧ D₀ i ≤ C * scale m g (a i)) →
    (∀ i, (√(u i))⁻¹ ≤ C*(D₀ i)^δ) →
    ∀ F S, Second μ.toMeasure (word S (mix F (normalized u (surface μ V m g ∘ a))
      (physical μ V δ ℓ m g a z D₀ r₀))) (exp (B * cost m g a))

variable [Fintype I]

theorem expense_large (z : I → Point 2) (R : I → ℝ) :
    (Fintype.card I : ℝ) ≤ expense z R :=
  le_add_of_nonneg_right (Network.Volume.nonneg _ _ _)

theorem expense_nonneg (z : I → Point 2) (R : I → ℝ) : 0 ≤ expense z R :=
  (Nat.cast_nonneg _).trans (expense_large z R)

theorem exp_price {J : ℝ} (hC : 1 ≤ C) (S : Finset I) (hs : (Fintype.card I:ℝ) ≤ J) :
    (C^2)^S.card ≤ exp ((2*C)*J) := by
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (card_le_univ S)
  have h₂ : C ≤ exp C :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ (sq_nonneg C)
    (pow_le_pow_left₀ (zero_le_one.trans hC) h₂ _) _).trans ?_
  rw [← exp_natCast_mul,← exp_natCast_mul]
  norm_num
  exact (mul_comm (S.card:ℝ) (2*C)).trans_le
    (mul_le_mul_of_nonneg_left (h₁.trans hs) (mul_nonneg zero_le_two (zero_le_one.trans hC)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
