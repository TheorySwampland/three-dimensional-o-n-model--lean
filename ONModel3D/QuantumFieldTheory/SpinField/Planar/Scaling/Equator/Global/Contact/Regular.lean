module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Table

/-! The slit used in the approximation has cutoff at most half a
radius. This avoids the tangency at cutoff one in the separated tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

open StatisticalMechanics
open Critical NonGaussian Real

def Regular (Y : ℝ → FieldLaw 2) (P : Set (FieldLaw 2))
    (F : Finset Sweep.Site → ℝ) : Prop :=
  ∀ v w l e : ℝ, 0 ≤ v → 0 ≤ w → 0 < e → e < l → l ≤ 1/2 →
    Arm.Determined Y P (fun t => mutualCost F (A (exp t) v l e) (B (exp t) w l e))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem Regular.trial {Y : ℝ → FieldLaw 2} {P : Set (FieldLaw 2)}
    {F : Finset Sweep.Site → ℝ} {v w l e : ℝ}
    (h : Regular Y P F) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : 0 < e) (hl : e < l) (hu : l ≤ 1/2) :
    Arm.Determined Y P (fun t => Arm.Slot.trial F (exp t) v w l e) := by
  obtain ⟨a,ha⟩ := h v w l e hv hw he hl hu
  obtain ⟨b,hb⟩ := h 0 w l e le_rfl hw he hl hu
  obtain ⟨c,hc⟩ := h v 0 l e hv le_rfl he hl hu
  obtain ⟨d,hd⟩ := h 0 0 l e le_rfl le_rfl he hl hu
  refine ⟨fun Q => a Q - b Q - c Q + d Q,fun Q hQ t ht hy => ?_⟩
  have h₁ := (ha Q hQ t ht hy).sub (hb Q hQ t ht hy)
  have h₂ := (h₁.sub (hc Q hQ t ht hy)).add (hd Q hQ t ht hy)
  simpa only [Function.comp_def,trial_eq,Arm.left_zero,Arm.right_zero] using h₂

theorem Regular.table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Regular (Arm.probe ν S p) (clusterLaws ν S p) (Plane.entropy ν)) :
    ∃ f, Arm.Table ν S p (Plane.entropy ν) f := by
  obtain ⟨_,_,hC,_,hbox⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have he := (Plane.box hν).exterior
  have hα : (0:ℝ) < 1/64 := by norm_num
  obtain ⟨_,_,hδ,_,_,hb⟩ := ends hν hα (by norm_num)
  have hu := (exact_coarse hν).sublinear hs (Plane.box hν) hbox hC
  refine Arm.finite_arms hν hS hp hs hu ?_
  intro v w hv hw
  apply Arm.of_approximation (probe_trajectory hν hS hp)
  intro ε hε
  obtain ⟨l,e,he',hl,hl',ha⟩ := hb.trial hs.submod he hδ hα (slit hν) hε
  refine ⟨_,h.trial hv.le hw.le he' hl hl',?_⟩
  filter_upwards [tendsto_exp_atTop.eventually ha] with t ht
  rw [Arm.joint,mul_comm (exp t) v,mul_comm (exp t) w]
  exact ht v hv.le w hw.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
