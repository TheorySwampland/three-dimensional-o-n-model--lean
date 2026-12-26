module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage

/-! The finite-volume subtraction uses the response between u and v
in the original box. Only the limit uses the displacement v − u. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge Scaling.Collision MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open scoped Topology

def finiteExcess (Λ : Finset Site) (x t u v y : Site) : ℝ :=
  (Dipole.corr (freeLaw betaChi Λ) (dipole x t u v y) -
    freeResponse betaChi_pos.le Λ u v * Split.U (freeLaw betaChi Λ) x t y y) / 2

theorem tendsto_finiteExcess {ν : State} (hν : IsFreeBoundaryState betaChi ν) (x t u v y : Site) :
    Tendsto (fun Λ => finiteExcess Λ x t u v y) atTop (𝓝 (excess ν x t u v y)) := by
  rw [free_unique hν free_at_chi]
  have hΛ : ∀ A : Finset Site, ∀ᶠ Λ : Finset Site in atTop, A ⊆ id Λ :=
    fun A => eventually_ge_atTop A
  exact ((Arm.tendsto_readCharge betaChi_pos.le (dipole x t u v y)).sub
    ((tendsto_freeResponse betaChi_pos.le hΛ u v).mul
      (tendsto_fourPoint betaChi_pos.le hΛ x t y y))).div_const 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
end
