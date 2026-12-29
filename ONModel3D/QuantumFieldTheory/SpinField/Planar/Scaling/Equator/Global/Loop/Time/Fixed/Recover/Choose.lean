module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Fixed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity

/-! Choose a fixed time cutoff, a bounded-density radius law, and a
positive cut angle for the comparison at one aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open NonGaussian (betaChi)
open Plane (entropy)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x : ℝ}

theorem exists_comparison (hν : IsFreeBoundaryState betaChi ν) (hx : exp x ≤ 1/16) :
    ∃ (n : ℕ) (a D : ℝ) (ρ : ProbabilityMeasure ℝ),
      0 < Ratio.mass 1 n ∧ a ∈ Ioc 0 (exp x/64) ∧ 0 ≤ D ∧
      (∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) ∧
      ∀ s, |Probe.test ρ 1 n s (read (entropy ν) x a) - (1/32:ℝ)*
        Probe.test ρ 1 n s (fun R r => Probe.impulse (entropy ν) R r -
          Probe.central (entropy ν) R r a)| ≤ D := by
  let ρ : ProbabilityMeasure ℝ := ⟨volume.restrict (Ioo (1:ℝ) 2),by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num⟩
  have hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2 := ae_restrict_mem measurableSet_Ioo
  have hρ' : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    hρ.mono fun _ hk => ⟨lt_trans (by norm_num) hk.1,hk.2⟩
  have hd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ρ.toMeasure ≤ C • (volume : Measure ℝ) := by
    refine ⟨1,by simp,?_⟩
    rw [one_smul]
    exact Measure.restrict_le_self
  obtain ⟨n,hn⟩ := Probe.positive_mass
  have hangle : 0 < 3*angleWidth := mul_pos (by norm_num) angleWidth_pos
  obtain ⟨A,C,hA,hC,hclose⟩ := Quiet.fixed_chord
    (Plane.strip hν) (Plane.reflection hν) (Probe.Straight.Side.exterior hν)
    (Plane.box hν).exterior (by norm_num)
    (Shoulder.bound hν (by norm_num : (0:ℝ) < 3/4) (by norm_num))
    (T := 1) (by norm_num) hρ hd hangle (show 0 < exp x/32 by positivity)
  let a := min A (exp x/64)
  have ha : a ∈ Ioc 0 (exp x/64) := ⟨lt_min hA (by positivity),min_le_right ..⟩
  have haA : a ∈ Ioc 0 A := ⟨ha.1,min_le_left ..⟩
  have haπ : a ∈ Icc 0 (π/2) := ⟨ha.1.le,by linarith only [ha.2,hx,pi_gt_three]⟩
  refine ⟨n,a,(1/32:ℝ)*(C*a),ρ,hn,ha,by positivity,hρ,fun s => ?_⟩
  refine test_compare (Plane.strip hν) haπ hρ' 1 s n fun u hu b hb => ?_
  apply hclose u hu (exp x*b) ?_ a haA s n
  refine ⟨?_,?_⟩
  · rw [show exp x/32 = exp x*(1/32) by ring]
    exact mul_le_mul_of_nonneg_left hb.1 (exp_pos x).le
  have h := mul_le_mul hx hb.2 (by linarith only [hb.1]) (by norm_num : (0:ℝ) ≤ 1/16)
  linarith only [h,pi_gt_three]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover
end
