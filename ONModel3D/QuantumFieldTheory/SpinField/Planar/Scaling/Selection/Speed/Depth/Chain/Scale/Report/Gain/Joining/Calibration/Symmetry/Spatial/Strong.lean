module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Limit

/-! Strong covariance is tested against every normal observation
that depends only on the unordered set of graph nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter
open Restart.Symmetry (Group3 Space Spin bits)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Turn (Same)

variable {κ A : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (β : Group3 →* Equiv.Perm A)

def Strong (η : Wide) (U : A → Mass F u) :=
  ∀ g a, Same η (Cube.action g (U (β g a))) (U a)

theorem plain (ρ : Group3 →* Equiv.Perm A) : Plain (bits ρ) Tag.mark := by
  intro g j a
  have he := Restart.Symmetry.mark (ρ (motion g)) 1 j (bits ρ (motion g) a)
  change Tag.mark j (((bits ρ) (motion g)).symm ((bits ρ) (motion g) a)) =
    (1:Restart.Symmetry.Spin).sign j * Tag.mark ((1:Restart.Symmetry.Spin).perm j) (bits ρ (motion g) a) at he
  rw [Equiv.symm_apply_apply,show (1:Restart.Symmetry.Spin).sign j = 1 from rfl,one_mul] at he
  exact he.symm

theorem strong_seed [Fintype A] (h : Room F u η γ) (p : Slot.Placement F u) (a Δ : ℝ) :
    Strong (bits β) η (Letter.Period.Magnetic.Recovery.Local.Start.initial h p a Δ) := by
  intro g k
  have hg := congrFun (Cube.fixed_seed h p β a Δ g) k
  rw [letter_apply] at hg
  rw [hg]
  exact Same.refl _

theorem combine (g f : Group3) (x : Mass F u) :
    Cube.action g (Cube.action f x) = Cube.action (f*g) x := by
  rw [Cube.action,Cube.action,Cube.action,Cube.push_mul,mul_inv_rev]

theorem split (g : Group3) (t : Restart.Symmetry.Spin) :
    (1,t) * g = motion g.1 * (1,t*g.2) := by
  ext <;> simp [motion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
