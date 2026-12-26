module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Short
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! For bounded separations reserve both remote labels. Their partners
lie in the local box, and the charge record gives a uniform positive
lower bound for the cost of each of the three marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion (Slope)
open Fusion.Estimate (Apart)
open Bridge.Arm (labels labels_cons labels_nil)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

theorem short (ρ : Slope) {ν : State} (hν : IsFreeBoundaryState betaChi ν) {K : ℝ}
    (hK : 1 ≤ K) (R : ℕ) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ {i j l : ℕ} {x t u v y z w : Site} {Y : Finset Site} {L δ : ℝ},
      Frame ρ ν K i j x t L → Apart (2^i) δ u v Y → 1 ≤ l → l ≤ 4*R →
      y ∈ Y → z ∈ Y → w ∈ Y →
      Dipole.corr ν (Mark.triple x t u v y z w) ≤ D * L *
        (((2:ℝ)^i)^ρ.val * amp ν i * (l:ℝ)^(-ρ.val))^3 := by
  let d := Fusion.B ν 1 / K * (↑(4*R:ℕ):ℝ)^(-ρ.val)
  have hk := zero_lt_one.trans_le hK
  have hd : 0 < d := mul_pos (div_pos (Qualification.amplitude_pos hν _) hk) (by positivity)
  refine ⟨120*K / d^3, by positivity, ?_⟩
  intro i j l x t u v y z w Y L δ hf h hl hll hy hz hw
  have hbox := Fusion.Estimate.Triple.in_box h hy hz hw
  have hb (q : Site) (hq : q ∈ [y,y,w,w,u]) : q ∈ box (4*2^i) := by
    have hq' : q ∈ [u,v,y,z,w] := by simp at hq ⊢; tauto
    exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp (hbox q hq')).trans
      (Nat.cast_le.mpr (by omega)))
  have ht := Fusion.Estimate.Triple.partner_pair hν x t [v,z,z] [y,y,w,w,u] rfl zero_le_one
    (mul_pos hk hf.pos).le
    (fun p _ s _ => (Dipole.corr_dipole hν p s) ▸ Dipole.corr_le_one ν _)
    (fun s hs q hq => hf.both s (hb s hs) q (hb q hq))
  have he : Mark.triple x t u v y z w =
      evaluation x * evaluation t * labels [v,z,z] / labels [y,y,w,w,u] := by
    simp only [Mark.triple, sq, labels_cons, labels_nil, mul_one, mul_assoc]
  rw [show ([y,y,w,w,u].length.factorial : ℝ) = 120 by norm_num [Nat.factorial],
    one_pow, mul_one] at ht
  have hs : d ≤ ((2:ℝ)^i)^ρ.val * amp ν i * (l:ℝ)^(-ρ.val) :=
    mul_le_mul (hf.record.floor hν hK)
      (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hll)
        (neg_nonpos.mpr (zero_le_one.trans ρ.property.1.le)))
      (by positivity) ((div_pos (Qualification.amplitude_pos hν _) hk).le.trans
        (hf.record.floor hν hK))
  rw [he]
  have hL := hf.pos
  calc
    _ ≤ 120 * (K * L) := ht
    _ = 120*K / d^3 * L * d^3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hs 3) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
