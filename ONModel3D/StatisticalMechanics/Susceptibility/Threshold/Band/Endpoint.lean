module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Prefix.Power

/-! The charge-to-spin ratio at arbitrary integer radii. The only temperature
used to evaluate the length-window comparison is its right endpoint. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band

open PhaseDiagram QuantumFieldTheory.SpinField Planar.Scaling.Thermal
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial betaChi_pos)
open NonGaussian.Qualification (amplitude)

theorem endpoint_ratio :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 1 ≤ C ∧ ∀ s R : ℕ, 1 ≤ s → s ≤ R →
      let ν := XY.freeState betaChi
      let d := fun n => amplitude ν n / axial ν n
      C⁻¹ * ((s : ℝ)/R)^(1-2*η) ≤ d R / d s ∧
      d R / d s ≤ C * ((s : ℝ)/R)^(2*η) := by
  have ht := Planar.Current.bounded_twist
  obtain ⟨l,hl,K,R,hK,hR,h⟩ := Length.Remote.peaks ht
  obtain ⟨_,_,_,η,C,hη,hη',hC,hp⟩ := Length.data_of_prefix ht
    (h.ends (by omega)) hK.le hR (h.sources 1) hl
  refine ⟨η,C,hη,hη',hC,fun s t hs hst => ?_⟩
  have hb : betaChi ∈ Set.Icc (betaChi / 2) betaChi :=
    ⟨half_le_self betaChi_pos.le,le_rfl⟩
  exact (hp _ hb s t hs hst (by rw [m_betaChi,mul_zero]; exact zero_le_one)).2.2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band
