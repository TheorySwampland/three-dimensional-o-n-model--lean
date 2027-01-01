module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Mirror

/-! The same algebra involution acts at every mesh resolution, so reflection
of any finite product can be checked on its separate original factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Spherical.Projection
open Spherical.Projection.Reflected (reflect)
set_option maxHeartbeats 440000
variable (M : Model F) (s : ℝ)

def reversal : Space M s →ₐ[ℝ] Space M s := by
  refine AlgHom.ofLinearMap (change M s) ?_ ?_
  · rw [← project_unit M s,change_project,Reflected.raw]
    refine atom_eq M s (funext fun x => ?_)
    rw [inventory_mirror,inventory_vacuum]
    rfl
  intro x y
  obtain ⟨u,rfl⟩ := surjective M s x
  obtain ⟨v,rfl⟩ := surjective M s y
  exact reflect_product M s u v

theorem reversal_project (x : N Graph) :
    reversal M s (project M s x) = project M s (reflect x) := rfl

theorem reversal_twice (x : Space M s) : reversal M s (reversal M s x) = x := by
  obtain ⟨x,rfl⟩ := surjective M s x
  rw [reversal_project,reversal_project,Reflected.twice]

variable {s}

theorem reversal_lift (hs : 0 < s) (r : ℝ) (x : N Graph) :
    reversal M r (lift M hs r x) = lift M hs r (reflect x) := by
  refine lift_equal (s := s) M r (pull_reflect.comp (reprice_pull M hs r))
    ((reprice_pull M hs r).comp pull_reflect) (fun g => ?_) x
  simp only [reprice_raw,Reflected.raw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
