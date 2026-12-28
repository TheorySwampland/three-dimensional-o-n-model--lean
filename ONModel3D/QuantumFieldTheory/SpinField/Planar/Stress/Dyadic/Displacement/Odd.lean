module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Extension

/-!
# Sixth-moment mirror control from the bounded odd estimate

A sparse inversion-symmetric array controls the tail above a fixed
multiple of the local sixth-moment norm. The shifted and unshifted
tail estimates use strictly smaller differences of radii, so passing
to a supremum over readings is unnecessary.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter
open scoped Topology

/-- For any exponent strictly between two and five halves, a uniform
bound on odd tests implies the same power with only a sixth moment. -/
theorem OddBounded.gain {ε K : ℝ} (h : OddBounded ν ε K)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hε : 0 < ε) (hε' : ε < 1/2) : ∃ A : ℝ, 0 < A ∧ OddGain ν ε A := by
  let q := 2 + ε
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨C,hC,hc⟩ := Odd.price_of_twist ht
  obtain ⟨d,hd⟩ := Odd.exists_small hC (by unfold q; linarith : q < 5/2)
  obtain ⟨k,hk⟩ := h
  obtain ⟨R,hR⟩ := eventually_atTop.mp hk
  obtain ⟨b,hb,hb',hh⟩ := Odd.threshold q d k
  let J := Real.sqrt (2*C) * (b:ℝ)^q
  let A := max (4*K*Odd.count d^2) (J+1)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hA : 0 < A := lt_of_lt_of_le (show 0 < J+1 by linarith) (le_max_right _ _)
  refine ⟨A,hA,1,?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with r hRr hr
  intro X hX hi ho h₆ s hs
  rw [one_mul] at hs
  have hctrl : Odd.Control ν A q r s := Odd.induct hν hA hq hC hc hb hR hd hb' hh
    (le_max_left _ _) ((show J ≤ J+1 by linarith).trans (le_max_right _ _)) hRr hr hs
  exact hctrl.extend hν hX hi ho h₆

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
