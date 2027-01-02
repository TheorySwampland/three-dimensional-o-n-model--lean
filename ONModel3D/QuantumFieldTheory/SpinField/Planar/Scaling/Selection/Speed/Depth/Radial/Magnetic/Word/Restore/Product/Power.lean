module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Cover
import Mathlib.Tactic.Linarith

/-! Remove the common exponential factor once from the iteration. The contraction uses the power of the number of trials alone. -/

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

open Chain.Scale.Report.Gain.Joining

variable {η ρ : ℝ} {p : I → Spot} {d : I → ℕ}

def renorm (D t ρ b : ℝ) := D - log ρ + b^2 / (1-t^2*ρ)

theorem rate_le (ht : 4 ≤ t) (hρ : 0 < ρ) (hs : t^2 * ρ < 1) : ρ ≤ 1 := by
  have hh : 1 ≤ t^2 := one_le_pow₀ (by linarith : 1 ≤ t)
  exact (le_mul_of_one_le_left hρ.le hh).trans hs.le

theorem renorm_nonneg (hD : 0 ≤ D) (ht : 4 ≤ t) (hρ : 0 < ρ) (hs : t^2 * ρ < 1) (b : ℝ) :
    0 ≤ renorm D t ρ b :=
  add_nonneg (sub_nonneg.mpr ((log_nonpos hρ.le (rate_le ht hρ hs)).trans hD))
    (div_nonneg (sq_nonneg _) (sub_pos.mpr hs).le)

variable [Fintype I]

theorem priced_second (h : Markov μ) (hv : Meet.Restart.Tight V) (hp : Wide p)
    (ht : 4 ≤ t) (hd : δ ≤ 1) (hb : 64*t ≤ b)
    (hρ : 0 < ρ) (hs : t^2 * ρ < 1) (hD : 0 ≤ D)
    (he : ∀ m ≤ (fun i => (p i).depth ht),
      (∫ ω, portions (events μ V δ t b p) m ω ∂μ.toMeasure) ≤
        exp (D * bill p) * ρ ^ (∑ i, innerCount m i))
    (S : Finset I) :
    Second μ.toMeasure (word S (fun i => (p i).read μ V δ t 0))
      (exp (renorm D t ρ b * bill p)) := by
  refine ⟨(Capped.product (S := S) (fun i _ => (p i).capped μ V δ t 0)).mem,?_⟩
  have ht' : (t^δ)^2 * ρ ≤ t^2 * ρ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rpow_nonneg (by linarith) _)
      ((rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t) hd).trans_eq (rpow_one t)) _) hρ.le
  let L := b^2 / (1-t^2*ρ)
  have hL : 0 ≤ L := div_nonneg (sq_nonneg _) (sub_pos.mpr hs).le
  have hl : b^2 / (1-(t^δ)^2*ρ) ≤ exp L :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hs) (sub_le_sub_left ht' _)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp L))
  have hi := (initial h hv hp.apart ht hd hb hρ.le (ht'.trans_lt hs)
    (fun m hm => (he m hm).trans (add_first hρ (rate_le ht hρ hs) p m D))).initial S
  have he' := mul_le_mul_of_nonneg_left hi (exp_pos ((D-log ρ)*bill p)).le
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at he'
  simp only [Meet.Marker.moment,Meet.Marker.weight,portions,Pi.zero_apply,range_zero,
    prod_empty,prod_const_one,one_mul,values] at he'
  refine he'.trans ?_
  have hc : (S.card:ℝ) ≤ bill p :=
    (Nat.cast_le.mpr (card_le_univ S)).trans (expense_large _ _)
  have hj : 0 ≤ renorm D t ρ b * bill p :=
    mul_nonneg (renorm_nonneg hD ht hρ hs b) (expense_nonneg _ _)
  refine le_trans ?_ (le_self_pow₀ (one_le_exp_iff.mpr hj) (by norm_num : (2:ℕ) ≠ 0))
  rw [renorm,add_mul,exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (sub_pos.mpr (ht'.trans_lt hs)).le)
    hl _).trans ?_
  rw [← exp_natCast_mul,mul_comm (S.card:ℝ)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
