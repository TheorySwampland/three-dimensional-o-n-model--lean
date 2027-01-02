module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Price

/-! An exceptional event may be tested on a finer grid after the whole family has been fixed. The cost of omitted visits only involves the original number of strings. -/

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

open Shield.Raw.Gate (recover)
open Noise (fine mapped)
open Division (Restores Moments)

variable [Nonempty (A × Tag.Bits)] [MeasurableSpace (A × Tag.Bits)]
    [MeasurableSingletonClass (A × Tag.Bits)] {q : Letters (A × Tag.Bits)}

theorem paid_field (hμ : Stress.ConformalLaw μ δ) (hq : V.sensor.draw μ = q)
    (hr : Restores μ (fun n => fine δ n V)) (hm : Moments μ)
    (hv : Budget μ V δ C) (ht : 4 ≤ t) (hb : 0 < b)
    (hη : 0 < η) (hC : C^2 ≤ b^2 * (η/2)) (hs : Paid q t η ρ D)
    [Fintype I] (hp : Wide p) (hd : d ≤ fun i => (p i).depth ht) :
    (∫ ω, portions (events μ V δ t b p) d ω ∂μ.toMeasure) ≤
      exp (D * bill p) * ρ ^ (∑ i, innerCount d i) := by
  let X : Position (innerCount d) → Field 2 → ℝ :=
    fun k => events μ V δ t b p k.1 (k.2.val+1)
  have h₁ (k : Position (innerCount d)) :
      Measurable[info (annuli p t (innerCount d) k)] (X k) :=
    (flag_measurable ((p k.1).measured μ V δ t (k.2.val+1)) b).mono
      (info_mono ((p k.1).strip_contains ht _)) le_rfl
  have h₂ (k : Position (innerCount d)) (x : Field 2) : 0 ≤ X k x ∧ X k x ≤ 1 := by
    unfold X events flag
    split <;> simp
  have h₃ (k : Position (innerCount d)) : (∫ ω, X k ω ∂μ.toMeasure) ≤ η/2 := by
    have hk : k.2.val < d k.1 - 1 := k.2.isLt
    exact (p k.1).rare hv ht (lt_of_lt_of_le (by omega : k.2.val+1 < d k.1) (hd _)) hb hC
  have h := recover hr hm (fun n => (mapped hμ n V).trans hq) h₁ h₂ h₃ hη
    (hs _ hp (innerCount d))
  refine (omit_first μ V δ t b p d).trans ?_
  have he (ω : Field 2) := position_product
    (fun i j => events μ V δ t b p i (j+1)) (innerCount d) ω
  simpa only [Shield.Frontier.moment,Shield.Frontier.reading,X,he] using h

variable [Fintype I]

theorem add_first (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (p : I → Spot) (d : I → ℕ) (D : ℝ) :
    exp (D * bill p) * ρ ^ (∑ i, innerCount d i) ≤
      exp ((D - log ρ) * bill p) * ρ ^ (∑ i, d i) := by
  have hl : 0 ≤ -log ρ := neg_nonneg.mpr (log_nonpos hρ.le hρ')
  have ha : ρ ^ (∑ i, innerCount d i) ≤
      exp (-log ρ * bill p) * ρ ^ (∑ i, d i) := by
    rw [neg_mul,exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
    have hb : (Fintype.card I:ℝ) ≤ bill p := expense_large _ _
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hb (neg_nonneg.mp hl))) (pow_nonneg hρ.le _)).trans ?_
    rw [mul_comm (log ρ),exp_natCast_mul,exp_log hρ,← pow_add]
    exact pow_le_pow_of_le_one hρ.le hρ' (removed_le d)
  rw [sub_eq_add_neg,add_mul,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
