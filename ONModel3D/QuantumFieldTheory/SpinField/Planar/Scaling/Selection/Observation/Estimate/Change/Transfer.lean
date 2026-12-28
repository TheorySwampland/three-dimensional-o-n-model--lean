module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support

/-! # Six-wall transfer at a scale independent of both measurements -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {m t M D q ε H K F T : ℝ} {r L : ℕ}

/-- Use the general free-wall theorem at power sixteen. -/
def TransferAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : ℝ) (r : ℕ) : Prop :=
  ∀ L : ℕ, 2*r ≤ L → ∀ X, InBox ν r X → ∀ B : ℝ, 0 ≤ B →
    (∀ s : ℕ, 2*r ≤ s → s ≤ L → (s:ℝ)^16 * Shell.mirror ν X s ≤ B) →
      (L:ℝ)^16 * prediction X L ≤ F * ((r:ℝ)^16 * prediction X r + B)

theorem eventually_transfer (h : Shell.TransfersL2 ν 16 F) :
    ∀ᶠ r in atTop, TransferAt ν F r := by
  filter_upwards [h] with r hr L hL X hx B hB hs
  simpa only [Real.rpow_ofNat] using hr L hL X hx.measurable hx.memLp hx.dependsOn B hB
    (by simpa only [Real.rpow_ofNat] using hs)

theorem transfer (hm : 0 < m) (ht : 0 < t) (ht' : t ≤ 1) (hM : 1 ≤ M)
    (hD : 1 ≤ D) (hT : 1 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hr : 0 < r) (hr' : (r:ℝ) ≤ D * (m * t * M)) (hL : 2*r ≤ L)
    (h₁ : (L:ℝ) ≤ T*m) (h₂ : m ≤ T*L)
    (ha : t ^ ε * M ^ (q+16) ≤ t^(ε/2))
    (htr : TransferAt ν F r) (hx : InBox ν r X)
    (hi : prediction X r ≤ K * intensity m t M q / (m * t^8))
    (hs : ∀ s : ℕ, 2*r ≤ s → s ≤ L → Shell.mirror ν X s ≤
      H * intensity m t M q / s * (t^4 + (r / (s:ℝ))^(3+ε))) :
    (L:ℝ)^4 * prediction X L ≤ F * ((K+2*H) * D^16) * T^27 * t^(ε/2) := by
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hT' := zero_lt_one.trans_le hT
  have hM' := zero_lt_one.trans_le hM
  have hu := initial_weight hm ht ht' hM hT hε' hK (Nat.cast_nonneg _) hr' hi
  have hv : 0 ≤ 2 * H * D^16 * allowance m t M q ε T := by unfold allowance; positivity
  have hb := htr L hL X hx _ hv (fun s h₁' h₂' =>
    mirror_weight hm ht ht' hM hD hT hε hε' hH (Nat.cast_pos.mpr (by omega))
      ((Nat.cast_le.mpr h₂').trans h₁) (Nat.cast_nonneg _) hr' (hs s h₁' h₂'))
  apply le_of_mul_le_mul_left _ (pow_pos hL' 12)
  rw [← mul_assoc, ← pow_add]
  refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) hF).trans ?_)
  have hc : allowance m t M q ε T ≤ (T*L)^12 * T^15 * t^(ε/2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h₂ 12) (by positivity))
      ha (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ K * D^16))
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * H * D^16))) hF).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
