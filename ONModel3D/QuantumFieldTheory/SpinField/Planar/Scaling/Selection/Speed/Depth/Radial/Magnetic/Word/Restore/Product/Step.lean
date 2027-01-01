module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Value
import Mathlib.Tactic.Linarith

/-! On a continuing slot the new report is read strictly inside the previous band, with no dependence of the comparison on the exterior weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical Reference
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

namespace Spot

variable (p : Spot)

theorem inner_motif (hv : Meet.Restart.Tight V) (ht : 4 ≤ t)
    (hj : j < p.depth ht) :
    Measurable[info (within (p.origin (j+1)) (p.size t (j+1)))]
      (motif V δ p.x p.r p.color) := by
  refine (local_motif hv).mono (info_mono ?_) le_rfl
  intro z hz
  change radius (z-p.x) ≤ 2*p.r.val/2 at hz
  change radius (z-p.x) ≤ p.size t (j+1)/2
  exact hz.trans (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 64) p.r.property.le).trans
      (p.lower ht (show j+1 ≤ p.depth ht from hj))) zero_le_two)

theorem ratio (ht : 4 ≤ t) (δ : ℝ) (j : ℕ) :
    (p.size t j / p.r.val)^δ = t^δ * (p.size t (j+1) / p.r.val)^δ := by
  rw [p.next ht,mul_div_assoc,Real.mul_rpow (by linarith : 0 ≤ t)
    (div_nonneg (p.size_pos ht _).le p.r.property.le)]

theorem step (h : Markov μ) (hv : Meet.Restart.Tight V) (ht : 4 ≤ t)
    (hj : j < p.depth ht) (hW : Capped μ.toMeasure W)
    (hw : Measurable[info (p.outside t j)] W) (h₀ : 0 ≤ᵐ[μ.toMeasure] W)
    (δ b : ℝ) :
    (∫ ω, W ω * p.read μ V δ t j ω ^ 2 ∂μ.toMeasure) ≤
      b^2 * (∫ ω, W ω ∂μ.toMeasure) +
      (t^δ)^2 * ∫ ω, W ω * flag b (p.read μ V δ t j) ω *
        p.read μ V δ t (j+1) ω ^ 2 ∂μ.toMeasure := by
  have hm : Capped μ.toMeasure (motif V δ p.x p.r p.color) :=
    ⟨motif_measurable,1,.of_forall motif_le⟩
  unfold read
  rw [p.ratio ht δ j]
  exact pay h (p.size_pos ht (j+1)) (p.size_pos ht j) (p.inside ht j)
    (p.apart ht j) hm (p.inner_motif hv ht hj) hW hw h₀ _ _ _

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
