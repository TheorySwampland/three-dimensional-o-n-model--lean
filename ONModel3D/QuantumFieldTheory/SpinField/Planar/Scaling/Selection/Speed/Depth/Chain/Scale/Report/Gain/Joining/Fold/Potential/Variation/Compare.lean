module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Combine the physical translation witnesses with the telescoped derivative at every large radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Power (extract weight center)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η e D c C : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k : ℕ} {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H V : Layers A}

variable {ρ M ε : ℝ} {hz : ∀ S x, 0 < entries z S x} {hh : Homogeneous z}

theorem forget {X : Hilbert z} {a : ℝ}
    (h : ApproxShifts hh hz k ρ M ε (X+a • (Hilbert.tests z).one)) :
    ApproxShifts hh hz k ρ M ε X := by
  obtain ⟨b,F,hF,h⟩ := h
  refine ⟨b-a,F,hF,?_⟩
  rw [sub_smul]
  convert h using 1
  abel

def need (d k : ℕ) := max (Update.Ring.input (d+1) k) (input d k)

set_option maxHeartbeats 1200000 in
theorem compare (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hp : Update.Ring.Physical ν η) (m d k : ℕ)
    (hk : 1 ≤ k) (he : 0 < e) (hD : 0 < D) :
    ∃ ρ > (0:ℝ), ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
      (hh : Homogeneous z) {H V : Layers A},
      Step ν hc q z η → Decays q (need d (2*k)) e D H → Decays q (need d (2*k)) e D V →
      ApproxShifts hh hz (2*k) ρ (exp (M*N)) (C*exp (-(ρ*N)))
        (summed z (gap hc hq z d H V)) := by
  obtain ⟨c,hc,C,hC,ht⟩ := estimate hp (screen hν hη) m d (2*k) (by omega) he hD
  obtain ⟨a,ha,hu⟩ := physical hν hη m d (2*k) (by omega) he D
  refine ⟨min c a,lt_min hc ha,((charge d:ℝ)+6)*a,by positivity,C+1,by positivity,?_⟩
  filter_upwards [hu] with N hu A _ _ _ _ q z K hi hq hz hh H V hs hH hV
  obtain ⟨b,hb⟩ := residual hk hc (ht hi hq hz hs
    (hH.mono (le_max_left ..) le_rfl le_rfl)
    (hV.mono (le_max_left ..) le_rfl le_rfl))
  have hw := hu hi hq hz hh hs (hH.mono (le_max_right ..) le_rfl le_rfl)
    (hV.mono (le_max_right ..) le_rfl le_rfl)
  refine (forget (hw.perturb (hb N) (by omega))).mono (min_le_right ..) le_rfl ?_
  rw [add_mul,one_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul (min_le_left ..) (Nat.cast_le.mpr (Nat.le_succ _))
        (Nat.cast_nonneg _) hc.le))) hC.le)
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (min_le_right ..) (Nat.cast_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
