module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Product

/-!
# Bounds for Fourier coefficients of signed observations

A centered reading can be paired with the deficit from the aligned
conditional mean. This replaces the full pinned weight by its excess
over the original law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge MeasureTheory
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles)

variable {V : Type} [Fintype V] [DecidableEq V] {S T : Finset V}
    {W F : Reading V} {K : ℝ} {q : XY.Charge V}

omit [Fintype V] in
theorem LocalCharge.fixed (hq : LocalCharge T q) (hd : Disjoint S T) (z : Angles V) :
    q (fixAngles S 1 z) = q z :=
  hq _ _ fun _ hi => ite_eq_right (Finset.disjoint_left.mp hd.symm hi)

private theorem integral_test {A B : Reading V} (hA : Continuous A) (hB : Continuous B)
    (hF : Continuous F) (hs : Supported S F) (hf : ∀ z, |F z| ≤ K)
    (h : ∀ a, |pinned S A a| ≤ pinned S B a) :
    |∫ z, F z * A z ∂XY.product V| ≤ K * ∫ z, B z ∂XY.product V := by
  rw [← Twist.integral_pinned S hA hF hs, ← Twist.integral_pinned_one S hB, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hF.mul (Twist.continuous_pinned _ hA)).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((Twist.continuous_pinned _ hB).const_mul K).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_)
  intro z
  dsimp only
  rw [abs_mul]
  exact mul_le_mul (hf z) (h z) (abs_nonneg _) ((abs_nonneg _).trans (hf z))

omit [Fintype V] [DecidableEq V] in
private theorem continuous_weighted (h : Continuous W) (q : XY.Charge V) :
    Continuous (fun z => XY.re (q z) * W z) :=
  (XY.continuous_re.comp (map_continuous q)).mul h

private theorem pinned_sub {A B : Reading V} (hA : Continuous A) (hB : Continuous B)
    (S : Finset V) (a : Angles V) :
    pinned S (fun z => A z - B z) a = pinned S A a - pinned S B a := by
  have hi {X : Reading V} (hx : Continuous X) :
      Integrable (fun z => X (fixAngles S a z)) (XY.product V) :=
    (hx.comp ((Twist.continuous_fixAngles S).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_sub (hi hA) (hi hB)

namespace Ferro

theorem fourier_bound (h : Ferro W) (hF : Continuous F) (hs : Supported S F) (hf : ∀ z, |F z| ≤ K)
    (hd : Disjoint S T) (hq : LocalCharge T q) :
    |fourier (signedLaw W F) q| ≤ K * fourier (pinLaw S W) q := by
  have hb := integral_test (continuous_weighted h.continuous q)
    (h.continuous.const_mul (peak W S q)) hF hs hf (fun a => by
      simp only [pinned, integral_const_mul]
      exact h.pinned_abs S a q)
  rw [integral_const_mul, ← mul_assoc] at hb
  rw [fourier_signedLaw, fourier_pinLaw W q (hq.fixed hd), abs_div, abs_of_pos h.mass_pos,
    div_le_iff₀ h.mass_pos]
  exact hb

theorem fourier_centered (h : Ferro W) (hF : Continuous F) (hs : Supported S F)
    (hf : ∀ z, |F z| ≤ K) (hz : (∫ z, F z * W z ∂XY.product V) = 0)
    (hd : Disjoint S T) (hq : LocalCharge T q) :
    |fourier (signedLaw W F) q| ≤ K * fourier (excessLaw S W) q := by
  let m := peak W S q
  let P (z) := m * W z
  let R (z) := XY.re (q z) * W z
  have hp : Continuous P := h.continuous.const_mul _
  have hr : Continuous R := continuous_weighted h.continuous q
  have hb := integral_test (A := fun z => P z - R z) (B := fun z => P z - R z)
    (hp.sub hr) (hp.sub hr) hF hs hf (fun a => by
    rw [pinned_sub hp hr]
    apply (abs_of_nonneg (sub_nonneg.mpr ?_)).le
    have he : pinned S P a = m * pinned S W a := by
      simp only [pinned, P, integral_const_mul]
    rw [he]
    exact (le_abs_self _).trans (h.pinned_abs S a q))
  have ht : (∫ z, F z * P z ∂XY.product V) = 0 := by
    simp only [P, mul_left_comm (F _) m, integral_const_mul, hz, mul_zero]
  have hm : (∫ z, P z ∂XY.product V) = m * mass W := integral_const_mul _ _
  have hi {X : Reading V} (hc : Continuous X) : Integrable X (XY.product V) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [mul_sub] at hb
  rw [integral_sub (hi (X := fun z => F z * P z) (hF.mul hp))
      (hi (X := fun z => F z * R z) (hF.mul hr)), ht, zero_sub, abs_neg,
    integral_sub (hi hp) (hi hr), hm] at hb
  rw [fourier_signedLaw, fourier_excessLaw S h.continuous, fourier_pinLaw W q (hq.fixed hd),
    fourier_normalized, abs_div, abs_of_pos h.mass_pos, div_le_iff₀ h.mass_pos,
    mul_assoc, sub_mul, div_mul_cancel₀ _ h.mass_pos.ne']
  exact hb

end Ferro

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
