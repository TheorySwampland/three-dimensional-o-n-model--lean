module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Priced

/-! A common geometric cost for the entire arrangement can be removed from every branch of the same finite iteration. -/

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
open Meet.Marker (portions weight moment Iteration mix)
variable {I : Type} [Fintype I] {p : I → Spot} {S : Finset I} {m : I → ℕ} {i : I}

local notation "val₀" => values μ V δ t p
local notation "evt" => events μ V δ t b p


open Meet.Marker (weight_insert weight_advance)
open Real
variable {ρ η J : ℝ}

theorem initial (h : Markov μ) (hv : Meet.Restart.Tight V) (hp : Apart p)
    (ht : 4 ≤ t) (hd : δ ≤ 1) (hb : 64*t ≤ b)
    (hρ : 0 ≤ ρ) (hs : (t^δ)^2 * ρ < 1)
    (he : ∀ m ≤ (fun i => (p i).depth ht),
      (∫ ω, portions evt m ω ∂μ.toMeasure) ≤ exp J * ρ ^ (∑ i, m i)) :
    Iteration (fun i => (p i).depth ht)
      (fun S m => exp (-J) * Meet.Marker.moment μ.toMeasure evt val₀ S m)
      ((t^δ)^2) (b^2) ρ := by
  have hp₀ := (exp_pos (-J)).le
  refine ⟨sq_nonneg _,sq_nonneg _,hρ,hs,?_,?_,?_⟩
  · intro m hm
    have hx := mul_le_mul_of_nonneg_left (he m hm) hp₀
    rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hx
    simpa only [Meet.Marker.moment,Meet.Marker.weight,prod_empty,one_pow,mul_one] using hx
  · intro S i hi m _ hstop
    rw [mul_left_comm (b^2)]
    refine mul_le_mul_of_nonneg_left ?_ hp₀
    have hm (S : Finset I) := capped_weight (μ := μ) (S := S) (V := V)
      (t := t) (b := b) (δ := δ) (p := p) (m := m)
    unfold Meet.Marker.moment
    rw [← integral_const_mul]
    refine integral_mono_ae (hm (insert i S)).integrable
      ((hm S).integrable.const_mul _) ?_
    filter_upwards [weight_nonneg (μ := μ) (V := V) (δ := δ) (t := t) (b := b)
      (p := p) (m := m) (S := S),(p i).terminal μ V ht hd hb] with ω hω h₁
    rw [weight_insert _ _ _ hi,hstop,mul_comm (b^2)]
    exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ _) hω
  intro S i hi m _ hm
  rw [mul_left_comm (b^2),mul_left_comm ((t^δ)^2),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hp₀
  unfold Meet.Marker.moment
  simp only [weight_advance _ _ m hi,weight_insert _ _ m hi]
  exact (p i).step h hv ht hm capped_weight (exterior ht hp hi) weight_nonneg δ b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
