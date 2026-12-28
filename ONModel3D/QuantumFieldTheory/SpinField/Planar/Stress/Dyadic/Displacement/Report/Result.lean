module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Finite

/-!
# Uniform sixth-moment control from fixed magnetic tests
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

variable {P : Parity} {F : Family} {q ε : ℝ}

theorem control (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hq : 0 ≤ q) (hq' : q < 5/2) (ha : Approximation P F) (hm : Detection ν q P F) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, r ≤ s → Control ν A q r s P := by
  obtain ⟨C,hC,hc⟩ := price_of_twist ht
  obtain ⟨d,hd⟩ := exists_small hC hq'
  have hp := count_pos d
  let η := 1 / (8 * count d^2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨k,U,hk⟩ := reduce hν ha hm hη
  obtain ⟨R,hR⟩ := eventually_atTop.mp hk
  obtain ⟨b,hb,hb',hh⟩ := threshold q d k
  let J := Real.sqrt (2*C) * (b:ℝ)^q
  let A := max U (J+1)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hA : 0 < A := lt_of_lt_of_le (show 0 < J+1 by linarith) (le_max_right _ _)
  have hK : 4 * (2*η*A) * count d ^ 2 ≤ A := by
    apply le_of_eq
    unfold η
    field_simp
    ring
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop 0] with r hRr hr s hs
  refine induct_local hν hA hq hC hc ?_ hd hb' hh hK
    ((show J ≤ J+1 by linarith).trans (le_max_right _ _)) hRr hr hs
  intro t l hRt _ htl he
  refine hR t hRt l ((Nat.mul_le_mul_right t hb).trans htl) A (le_max_left _ _) ?_
  intro m p htm hm hmp hl
  exact he m p (hRt.trans htm) hm hmp hl

theorem gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hε : 0 < ε) (hε' : ε < 1/2) (ha : Approximation .full F)
    (hm : Detection ν (2+ε) .full F) :
    ∃ A : ℝ, 0 < A ∧ OddGain ν ε A := by
  obtain ⟨A,hA,hc⟩ := control hν ht (by positivity) (by linarith) ha hm
  refine ⟨A,hA,1,?_⟩
  filter_upwards [hc] with r hr X hX hi ho h₆ s hs
  rw [one_mul] at hs
  exact (hr s hs).extend hν hX hi ho h₆

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
