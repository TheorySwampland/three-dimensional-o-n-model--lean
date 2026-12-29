module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Trial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! W4 for the planar entropy. One cutoff controls both physical arms,
including radial truncations, at every positive lattice radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

open StatisticalMechanics
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α : ℝ}

theorem bounds (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1/32) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ {r v w : ℝ}, 0 < r → 0 < v → v ≤ δ → 0 ≤ w →
        0 ≤ contact (Plane.entropy ν) r (v*r) (w*r) ∧
        contact (Plane.entropy ν) r (v*r) (w*r) ≤ excess (Plane.entropy ν) r (v*r) ∧
        excess (Plane.entropy ν) r (v*r) ≤ K*v^α*(1+|Real.log v|) := by
  obtain ⟨δ,K,hδ,_,hK,h⟩ := short hν hα ha
  refine ⟨δ,K,hδ,hK,?_⟩
  intro r v w hr hv hu hw
  have hs := Plane.strip hν
  exact ⟨contact_nonneg hs.submod hs.translate r (mul_pos hv hr).le (mul_nonneg hw hr.le),
    contact_le_excess hs.submod hs.translate hs.nonneg r (mul_pos hv hr).le (mul_nonneg hw hr.le),
    h.excess_le hs hr hv hu⟩

theorem ends (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1/32) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧ Ends (Plane.entropy ν) α δ K :=
  ends_of (Plane.strip hν) (Plane.box hν).exterior (Plane.reflection hν) hα
    (shoulder hν hα ha)

theorem angle (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1/32) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ {r v w d : ℝ}, 0 < r → 0 ≤ v → 0 ≤ w → 0 < d → d ≤ δ →
        contact (Plane.entropy ν) r (v*r) (w*r) - polar (Plane.entropy ν) r v w d ∈
          Icc 0 (K*d^α) := by
  obtain ⟨δ,K,hδ,hu,hK,h⟩ := ends hν hα ha
  refine ⟨δ/2,K*2^α,half_pos hδ,by positivity,?_⟩
  intro r v w d hr hv hw hd hd'
  exact h.angle hr hv hw hd (by linarith only [hd',hu]) (by linarith only [hd'])

theorem fine (hν : IsFreeBoundaryState betaChi ν)
    (hm : Arm.Buffer.Slit (Plane.entropy ν)) : Arm.Fine (Plane.entropy ν) := by
  have hα : (0:ℝ) < 1/64 := by norm_num
  obtain ⟨_,_,hδ,_,_,h⟩ := ends hν hα (by norm_num)
  exact h.fine (Plane.strip hν).submod (Plane.box hν).exterior hδ hα hm

theorem coarse (hν : IsFreeBoundaryState betaChi ν)
    (hm : Arm.Buffer.Slit (Plane.entropy ν)) : Arm.Coarse (Plane.entropy ν) := by
  have hα : (0:ℝ) < 1/64 := by norm_num
  obtain ⟨_,_,hδ,_,_,h⟩ := ends hν hα (by norm_num)
  exact h.coarse (Plane.strip hν).submod (Plane.box hν).exterior hδ hα hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
