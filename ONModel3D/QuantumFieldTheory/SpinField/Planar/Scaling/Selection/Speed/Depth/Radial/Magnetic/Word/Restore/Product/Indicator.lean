module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Value
import Mathlib.Tactic.Linarith

/-! Chebyshev on a single field sphere in its current units. The same cutoff works at the last admissible radius and for either type of mark. -/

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

variable {ε : ℝ}

theorem rare_one (hX : Capped μ.toMeasure X) (hs : Second μ.toMeasure X C)
    (hb : 0 < b) (he : C^2 ≤ b^2 * ε) :
    (∫ ω, flag b X ω ∂μ.toMeasure) ≤ ε := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  rw [← integral_const_mul]
  refine le_trans ?_ (hs.2.trans he)
  refine integral_mono ((hX.flagged b).integrable.const_mul _) hs.1.integrable_sq ?_
  intro ω
  change b^2 * flag b X ω ≤ X ω ^ 2
  unfold flag
  split
  next h =>
    rw [mul_one,← sq_abs (X ω)]
    exact pow_le_pow_left₀ hb.le h.le _
  rw [mul_zero]
  exact sq_nonneg _

theorem Spot.rare (q : Spot) (h : Budget μ V δ C)
    (ht : 4 ≤ t) (hj : j < q.depth ht) (hb : 0 < b) (he : C^2 ≤ b^2 * ε) :
    (∫ ω, flag b (q.read μ V δ t j) ω ∂μ.toMeasure) ≤ ε :=
  rare_one (q.capped μ V δ t j) (q.second h ht hj.le) hb he

theorem threshold (C : ℝ) (he : 0 < ε) (ht : 4 ≤ t) :
    ∃ b, 64*t ≤ b ∧ 0 < b ∧ C^2 ≤ b^2 * ε := by
  let b := max (64*t) (√(C^2 / ε))
  have hb : 64*t ≤ b := le_max_left _ _
  refine ⟨b,hb,by linarith, (div_le_iff₀ he).mp ?_⟩
  exact le_trans (Real.sq_sqrt (div_nonneg (sq_nonneg C) he.le)).symm.le
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right _ _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
