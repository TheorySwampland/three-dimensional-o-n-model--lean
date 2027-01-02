module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Piece

/-! Reserve an arbitrary exponential factor on every child site by increasing the packet weight and the charge for each component. -/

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

def quote (s : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :=
  if X ∈ D then Activity.size (d X) else s

theorem quote_nonneg (hs : 0 ≤ t) : 0 ≤ quote d t D X := by
  rw [quote]
  split
  · exact sum_nonneg fun _ _ => norm_nonneg _
  exact hs

theorem quota (hq₁ : 0 < q₁) (hK : 0 ≤ K) (hq : exp K * q₁ ≤ q) :
    q₁^2 * exp K ≤ q^2 := by
  have he := Real.one_le_exp_iff.mpr hK
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by positivity) hq₁.le) hq 2)
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ he (by decide)) (sq_nonneg _)

theorem covered (v : ↥(options m A p))
    (ha : Fast.On q S d t) (ht : 0 ≤ t)
    (hq₁ : 0 < q₁) (hK : 0 ≤ K) (hq : exp K * q₁ ≤ q)
    (hS : p.1 ⊆ S) (hX : X ∈ p.1) :
    quote d (c*t) v.val X * (q₁^2 * exp K)^(X.card-1) ≤ max 1 c * t := by
  rw [quote]
  by_cases hx : X ∈ v.val
  · rw [ite_eq_left hx,mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (quota hq₁ hK hq) _)
      (show 0 ≤ Activity.size (d X) from sum_nonneg fun _ _ => norm_nonneg _)).trans
      ((ha X (hS hX)).trans (le_mul_of_one_le_left ht (le_max_left ..)))
  obtain ⟨y,_,rfl⟩ := mem_image.mp ((mem_options.mp v.property).2.1 (mem_sdiff.mpr ⟨hX,hx⟩))
  rw [ite_eq_right hx,marker,card_singleton,Nat.sub_self,pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) ht

theorem discount {z : ℝ} (hx : X.Nonempty) (hq₁ : 0 < q₁)
    (hz : z * (q₁^2 * exp K)^(X.card-1) ≤ max 1 c * t)
    (hL : 2 * exp K * max 1 c * t ≤ L) :
    z ≤ L / (q₁^2)^(X.card-1) * ((1/2) * exp (-K * (X.card:ℝ))) := by
  rw [neg_mul,Real.exp_neg,Real.exp_mul_natCast]
  have he : exp K ^ X.card = exp K ^ (X.card-1) * exp K := by
    rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr hx)]
  have hs : z * ((q₁^2)^(X.card-1) * (2 * exp K^X.card)) ≤ L := by
    rw [he]
    rw [mul_pow] at hz
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hz
      (show 0 ≤ 2 * exp K by positivity)).trans (le_trans (le_of_eq (by ring)) hL))
  refine ((le_div_iff₀ (by positivity)).mpr hs).trans_eq ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end
