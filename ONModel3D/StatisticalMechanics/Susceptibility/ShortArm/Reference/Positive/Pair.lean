module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Ward

/-! Translation of a transverse pair to a displacement on a periodic
reference graph. This identity also applies at zero field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Positive

open FixedCenter.Large.Response (tilt mean_pair pair_neg)
open Stiffness.Slab (torusKernel)
open LeeYang (mean)

variable {N : ℕ+} {β h : ℝ} {j a : Fin N} {I : Type} [AddCommGroup I] [Fintype I]

theorem mean_eq (p : Site →+ I) (x y : Site) :
    mean (tilt β p j h) (fun σ => (σ (p x)).val a * (σ (p y)).val a) =
      torusKernel j a β h p (p (x-y)) := by
  rw [mean_pair,Kernel.torus_eq_pair,map_sub,← neg_sub (p y) (p x),pair_neg]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Positive
