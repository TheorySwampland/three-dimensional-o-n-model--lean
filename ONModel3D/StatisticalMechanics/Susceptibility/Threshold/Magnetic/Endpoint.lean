module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold

/-! Both magnetic estimates at the free susceptibility threshold. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open QuantumFieldTheory.SpinField
open NonGaussian (betaChi)
open Planar.Scaling

theorem wall_at {ν : Direction.Law} (hν : IsFreeBoundaryState betaChi ν) :
    ∀ b, Direction.WallPower betaChi ν b :=
  wall ⟨⟨half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩,
    free_unique hν NonGaussian.Threshold.free_at_chi⟩ Determinant.axial_power
    Thermal.m_betaChi (Magnet.mirror_power hν)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
