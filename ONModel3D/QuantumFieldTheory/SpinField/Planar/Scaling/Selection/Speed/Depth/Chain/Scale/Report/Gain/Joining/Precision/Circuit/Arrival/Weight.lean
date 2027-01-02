module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Discount

/-! Combine the selected component prices. The denominator covers every vacancy assignment and no old letter is counted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival

open Finset Acceleration Calibration Turn
open Register (Packet)
open Real (exp)
open Network Network.Flow
open Parent (Entries)
open Lift (marker)
open Regroup (options mem_options)
open Draw (Marked)
open scoped Classical

variable {κ C : Type} [Fintype C] {F : Frame κ} {m : ℕ} {r u H t c q q₁ K L : ℝ}
    {p : Marked} {D S : Finset (Finset Site)} {A X : Finset Site}
    (d : Entries C F u r)

set_option maxHeartbeats 800000
variable (w : Finset Site → ℝ) (v : ↥(options m A p))

local notation "s₀" => Register.size (Sigma.fst p)

theorem quote_product (s : ℝ) :
    (∏ X ∈ p.1, quote d s v.val X) =
      s^(p.1 \ v.val).card * ∏ X ∈ v.val, Activity.size (d X) := by
  rw [← prod_sdiff (mem_options.mp v.property).1]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun X hX => ite_eq_left hX)
  rw [← prod_const]
  exact prod_congr rfl fun X hX => ite_eq_right (mem_sdiff.mp hX).2

theorem weight (hw : ∀ X, 0 < w X) (hs : 0 ≤ t)
    (he : ∀ X ∈ p.1, quote d t v.val X ≤ w X * ((1/2) * exp (-K * (X.card:ℝ)))) :
    (∏ X ∈ p.1, w X)⁻¹ *
      (t^(p.1 \ v.val).card * ∏ X ∈ v.val, Activity.size (d X)) ≤
      (1/2)^p.1.card * exp (-K * (s₀:ℝ)) := by
  have hh := prod_le_prod₀ (s := p.1) (fun _ _ => quote_nonneg d hs) he
  rw [quote_product,prod_mul_distrib,prod_mul_distrib,prod_const,
    ← Real.exp_sum,← mul_sum,← Nat.cast_sum] at hh
  exact (inv_mul_le_iff₀ (prod_pos fun _ _ => hw _)).mpr hh

theorem count (m : ℕ) (A : Finset Site) (p : Marked) :
    (Fintype.card ↥(options m A p) : ℝ) * (1/2)^p.1.card ≤ 1 := by
  have hc : Fintype.card ↥(options m A p) ≤ 2 ^ p.1.card := by
    rw [Fintype.card_coe,← card_powerset]
    exact card_le_card (filter_subset _ _)
  have hk : (Fintype.card ↥(options m A p) : ℝ) ≤ (2 : ℝ)^p.1.card := by exact_mod_cast hc
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
  exact hk

theorem sum_bound {a : ↥(options m A p) → ℝ}
    (ha : ∀ v, a v ≤ (1/2)^p.1.card * exp (-K * (s₀:ℝ))) :
    ∑ v, a v ≤ exp (-K * (s₀:ℝ)) := by
  refine (sum_le_sum (fun v _ => ha v)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (count m A p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end
