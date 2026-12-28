module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Far

/-! An arbitrary separation factor can be chosen before the temperature.
At bounded mark separation the single far-leg inequality suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window

open MeasureTheory NonGaussian NonGaussian.NearLeg
open Return (Active)
open Mirror Bridge Bridge.Arm Dipole
open Dipole.Label (Far labels_append)
open Bridge.Occupation (SeparatedCharge)
open Qualification (amplitude)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a b : Site} {S : Finset Site}
    {W : ℝ}

theorem short (hν : Active ν) (m l : ℕ) (hw : 0 ≤ W)
    (hg : ∀ z ∈ S, twoPoint ν (b-z) ≤ W) :
    SeparatedCharge ν a b S m l (2*m*W) := by
  intro X Y hm _ hs _
  let p := (labels X / labels Y)^2 * (evaluation a * evaluation b)
  have he : p / 1 = evaluation b * labels (a::(X++X)) / labels (Y++Y) := by
    simp only [p,div_one,labels_cons,labels_append,sq]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  have h := hν.corr_leg p 1 b _ _ he
  rw [corr_one,mul_one] at h
  refine h.trans ((legSum_mono (g := fun _ => W) ?_).trans ?_)
  · intro z hz
    rw [one_mul,hν.corr_dipole]
    have hy := (List.mem_append.mp hz).elim id id
    exact (mul_le_of_le_one_left (hν.twoPoint_nonneg _) (corr_le_one _ _)).trans
      (hg z (hs z (List.mem_append_right X hy)))
  · rw [legSum_const,List.length_append]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : Y.length+Y.length ≤ 2*m)) hw

theorem drop {A : ℝ} (hA : 0 < A) :
    ∃ d : ℕ, 0 < d ∧ ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}, Active ν →
      ∀ r : ℕ, 0 < r → A * Threshold.axial ν (d*r) ≤ Threshold.axial ν r := by
  obtain ⟨m,hm⟩ := exists_nat_gt (A * 4000000)
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm' := Nat.cast_pos.mp hp
  refine ⟨256*m^7,by positivity,fun hν r hr => ?_⟩
  rw [show 256*m^7*r = 256*r*m^7 by ring]
  refine (mul_le_mul_of_nonneg_left (Critical.Drop.axial_power_gain hν.regular hr hm')
    hA.le).trans ?_
  rw [← mul_assoc,← mul_div_assoc]
  exact mul_le_of_le_one_left (hν.axial_nonneg _) ((div_le_one hp).mpr hm.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window
