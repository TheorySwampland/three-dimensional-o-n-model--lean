module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Unit

/-! The requested estimate ranges over all subproducts including the empty product, with a single constant for the marker and the approximating point. -/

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

def Subproducts (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ : ℝ) (m g : ℕ)
    (C B : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (a : I → Signal.Mark)
    (z : I → Point 2) (D₀ u : I → ℝ) (r₀ : Spacing),
    Placement m g a z r₀ →
    (∀ i, 0 < D₀ i ∧ D₀ i ≤ C * scale m g (a i)) →
    (∀ i, (√(u i))⁻¹ ≤ C*(D₀ i)^δ) →
    ∀ F S, Second μ.toMeasure (word S (mix F (normalized u (surface μ V m g ∘ a))
      (physical μ V δ ℓ m g a z D₀ r₀))) (B ^ S.card)

variable [DecidableEq I] (h : Placement m g a z r₀)

theorem changed (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hC : 1 ≤ C) (hl : 0 < ℓ) (hℓ : ℓ⁻¹ ≤ C)
    (hD : ∀ i, 0 < D₀ i ∧ D₀ i ≤ C * scale m g (a i))
    (hu : ∀ i, (√(u i))⁻¹ ≤ C*(D₀ i)^δ) (F S : Finset I)
    (hB : 0 ≤ B)
    (hs : Second μ.toMeasure
      (word S (fun i => (h.choose F i).read μ V δ t 0)) (B^S.card)) :
    Second μ.toMeasure (word S (mix F (normalized u (surface μ V m g ∘ a))
      (physical μ V δ ℓ m g a z D₀ r₀))) ((C^2 * B)^S.card) := by
  let s := amount δ ℓ m g a D₀ u F
  have he : word S (mix F (normalized u (surface μ V m g ∘ a))
      (physical μ V δ ℓ m g a z D₀ r₀)) =
      (∏ i ∈ S, s i) • word S (fun i => (h.choose F i).read μ V δ t 0) := by
    funext ω
    rw [← show (fun i => s i • (h.choose F i).read μ V δ t 0) =
      mix F (normalized u (surface μ V m g ∘ a)) (physical μ V δ ℓ m g a z D₀ r₀) from
      funext fun i => (h.equality F i μ V δ ℓ t D₀ u (fun i => (hD i).1)).symm]
    exact Meet.Marker.word_scale S s _ _
  have ha : |∏ i ∈ S, s i| ≤ (C^2)^S.card := by
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
      amount_le h hd hd' hC hl hℓ hD hu F i).trans_eq (prod_const _)
  rw [he,mul_pow]
  exact Meet.Calibration.enlarge (Meet.Calibration.multiply _ hs (pow_nonneg hB _))
    (mul_nonneg (abs_nonneg _) (pow_nonneg hB _))
    (mul_le_mul_of_nonneg_right ha (pow_nonneg hB _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
