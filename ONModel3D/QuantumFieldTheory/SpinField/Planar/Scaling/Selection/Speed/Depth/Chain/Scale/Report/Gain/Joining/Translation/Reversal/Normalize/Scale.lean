module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Tilt

/-! Absorb a common analytic factor into one site of the very same support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] (Z : Tilt A)

structure Factor where
  val : ℂ → ℂ
  unit : val 0 = 1
  regular : AnalyticAt ℂ val 0
  real : RealNear val

variable (p : Factor)

def tilt : Tilt A where
  base := Z.base
  zone := Z.zone
  u x a z := if h : Z.zone.Nonempty then
    if x = h.choose then p.val z * (1 + Z.u x a z) - 1 else Z.u x a z
    else Z.u x a z
  off x hx a z := by
    split
    · rename_i h
      rw [ite_eq_right (show x ≠ h.choose from fun e => hx (e.symm ▸ h.choose_spec)),Z.off x hx]
    exact Z.off x hx a z
  zero x a := by simp [Z.zero,p.unit]
  analytic x a := by
    by_cases h : Z.zone.Nonempty
    · by_cases hx : x = h.choose
      · simp only [dite_eq_left h,ite_eq_left hx]
        exact (p.regular.mul (analyticAt_const.add (Z.analytic x a))).sub analyticAt_const
      simpa only [dite_eq_left h,ite_eq_right hx] using Z.analytic x a
    simpa only [dite_eq_right h] using Z.analytic x a
  real x a := by
    filter_upwards [p.real,Z.real x a] with t ht ht'
    split
    · split
      · simp [Complex.mul_im,ht,ht']
      exact ht'
    exact ht'

def effective (z : ℂ) := if Z.zone.Nonempty then p.val z else 1

theorem raw (w : Site → A) (z : ℂ) :
    (tilt Z p).raw ∅ w z = effective Z p z * Z.raw ∅ w z := by
  by_cases h : Z.zone.Nonempty
  · have he : (tilt Z p).raw {h.choose} w z = Z.raw {h.choose} w z := by
      unfold Tilt.raw
      refine prod_congr rfl ?_
      intro i hi
      have hx := notMem_singleton.mp (mem_sdiff.mp hi).2
      simp only [tilt,dite_eq_left h,ite_eq_right hx]
    rw [(tilt Z p).raw_insert ∅ h.choose (notMem_empty _),
      Z.raw_insert ∅ h.choose (notMem_empty _),insert_empty_eq,he]
    simp [effective,tilt,h,mul_assoc]
  simp [effective,tilt,Tilt.raw,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
