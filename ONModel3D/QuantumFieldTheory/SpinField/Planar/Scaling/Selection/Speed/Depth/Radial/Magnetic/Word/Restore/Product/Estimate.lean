module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Indicator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Iteration
import Mathlib.Tactic.Linarith

/-! Reduce field subproducts to simultaneous upper level sets on separated strings of current spheres. The required decay only pays the square of one change of scale. -/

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

variable {ρ ε : ℝ} {p : I → Spot}

def Wide (p : I → Spot) : Prop :=
  ∀ i k, i ≠ k → 16 * ((p i).R + (p k).R) ≤ radius ((p i).y - (p k).y)

theorem Wide.apart (h : Wide p) : Apart p := by
  intro i k hi
  linarith only [h i k hi,(p i).start,(p k).start]

def Concentration (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ : ℝ) (ht : 4 ≤ t) (b ρ : ℝ) :=
  ∀ {I : Type} [Fintype I] (p : I → Spot), Wide p →
    ∀ n ≤ (fun i => (p i).depth ht),
      (∫ ω, portions (events μ V δ t b p) n ω ∂μ.toMeasure) ≤ ρ ^ (∑ i, n i)

def fee (t b ρ C : ℝ) := C^2 * √(b^2 / (1-t^2*ρ))

theorem estimate (h : Markov μ) (hv : Meet.Restart.Tight V)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 1 ≤ C) (hl : 0 < ℓ) (hℓ : ℓ⁻¹ ≤ C)
    (ht : 4 ≤ t) (hb : 64*t ≤ b) (hρ : 0 ≤ ρ) (hs : t^2 * ρ < 1)
    (he : Concentration μ V δ ht b ρ) (m g : ℕ) :
    Subproducts μ V δ ℓ m g C (fee t b ρ C) := by
  intro I _ _ a z D₀ u r₀ hz hD hu F S
  have hp : Wide (hz.choose F) := hz.wide F
  have ht' : (t^δ)^2 * ρ ≤ t^2 * ρ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rpow_nonneg (by linarith) _)
      ((rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t) hd').trans_eq
        (rpow_one t)) _) hρ
  have hi := second h hv hp.apart ht hd' hb hρ (ht'.trans_lt hs)
    (he _ hp) S
  apply changed hz hd hd' hC hl hℓ hD hu F S (sqrt_nonneg _) (t := t)
  refine Meet.Calibration.enlarge hi (pow_nonneg (sqrt_nonneg _) _) ?_
  exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt
    (div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hs) (sub_le_sub_left ht' _))) _

theorem fee_ge (ht : 4 ≤ t) (hb : 64*t ≤ b) (hρ : 0 ≤ ρ)
    (hs : t^2 * ρ < 1) (hC : 1 ≤ C) : 1 ≤ fee t b ρ C := by
  have hc : 1 ≤ b^2 / (1 - t^2*ρ) := by
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    rw [one_mul]
    exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hρ)).trans (one_le_pow₀ (by linarith : 1 ≤ b))
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (Real.one_le_sqrt.mpr hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
