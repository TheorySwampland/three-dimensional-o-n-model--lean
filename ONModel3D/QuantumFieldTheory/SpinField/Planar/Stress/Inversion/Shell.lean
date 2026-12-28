module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Degenerate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.State

/-! Apply the stationary-curve argument to the actual magnetic
diameters in their spherical reflection space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Shear (Direction shellState)
open scoped RealInnerProductSpace

variable {K : Kernel 2} {Δ r : ℝ}

theorem realizable (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) :
    RealizesShell K r (shellState (magneticExtension K) Δ r) :=
  ⟨Shear.shellState_regular hc hr hr', Shear.shellState_isotropic hc hr hr',
    Shear.shellState_antipodal hc hr hr', Shear.shellState_inner hc
      (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) hr hr'⟩

def VanishingDeficit (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝[>] 0) ∧
    Tendsto (fun n => Shear.Angle.deficit (shellState (magneticExtension K) Δ (R n)) /
      (R n) ^ 6) atTop (𝓝 0)

theorem highModes_of_shell (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hd : VanishingDeficit K Δ) : HighModes K := by
  obtain ⟨r, hr, hlim⟩ := hd
  refine highModes_of_deficit hc (U := fun j => shellState (magneticExtension K) Δ (r j))
    hr ?_ hlim
  filter_upwards [hr.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ))] with j hj
  exact realizable hc hj.1 hj.2

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
