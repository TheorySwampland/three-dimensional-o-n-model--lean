module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

/-! # Joint likelihood and trial tests from the finite matching estimates

The replicated signs supply the raw polynomial moments. The average
effect of clipping is charged only to the original magnetic windows,
including the single trial window when it is present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open Signs Signs.Tail

variable {μ : Channel.State} {X : ℝ} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag} {m : Tag → ℝ} {B : Tag → Tag → ℝ}
    {v b u w : ℝ} {q r : ℕ}

theorem excess_old (c : Copies X D 1) (hc : Disjoint A c.labels)
    (hw : WordBound μ (A ∪ c.labels) m B) (hB : ∀ i k, B i k = B k i)
    (hs : Small A m B q) (hq : 2 ≤ q) (hq' : Even q) (hn : A.card * rate q ≤ 1 / 2)
    (hu : Copy.bulk A c (2 * price r) m B ≤ u) (ht : u ≤ 1/2)
    (hv : 0 < v) (hb : 0 ≤ b) (hb' : 2 * u ≤ b) :
    (∫⁻ y, ENNReal.ofReal (excess v
      (centeredValue μ X D A y (fun _ => 1))) ∂referenceLaw) ≤
      ENNReal.ofReal (allowance v b r A q) := by
  have hi := Replica.transfer continuous_const (Copy.make X D A) (Copy.disjoint X D A)
    (Copy.power_old c hc hw hB r hu ht)
  exact expected_le X D A hv hb (fun p => center_old μ X D A p hq)
    (hi.trans (pow_le_pow_left₀ (by simp) (ENNReal.ofReal_le_ofReal hb') _))
    (fee_le X D A hs (hw.restrict subset_union_left) hB hq' hn)

theorem excess_trial (c : Copies X D 1) (hc : Disjoint (insert j A) c.labels)
    (hw : WordBound μ (insert j A ∪ c.labels) m B) (hB : ∀ i k, B i k = B k i)
    (hs : Small (insert j A) m B q) (hj : j ∉ A) (hq : 2 ≤ q) (hq' : Even q)
    (hn : (insert j A).card * rate q ≤ 1 / 2)
    (hu : Copy.bulk A c (2 * price r) m B ≤ u) (ht : u ≤ 1/2)
    (ht' : Copy.bulk A c (2 * (2 * price r)) m B ≤ 1/2)
    (hw' : Copy.column A c j B ≤ w) (hv : 0 < v) (hb : 0 ≤ b)
    (hb' : 4 * m j ^ 2 * u + 8 * (2 * price r) * w ≤ b) (i : Fin 2) :
    (∫⁻ y, ENNReal.ofReal (excess v
      (centeredValue μ X D A y (Tail.clipped j i))) ∂referenceLaw) ≤
      ENNReal.ofReal (allowance v b r (insert j A) q) := by
  have hi := Replica.transfer (continuous_leg j i) (Copy.make X D (insert j A))
    (Copy.trial_disjoint X D j A)
    (Copy.power_trial c hc hw hB hj i r hu ht ht' hw')
  exact expected_le X D A hv hb (fun p => center_trial μ X D A p hj hq i)
    (hi.trans (pow_le_pow_left₀ (by simp) (ENNReal.ofReal_le_ofReal hb') _))
    (fee_le X D A hs (hw.restrict subset_union_left) hB hq' hn)

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
