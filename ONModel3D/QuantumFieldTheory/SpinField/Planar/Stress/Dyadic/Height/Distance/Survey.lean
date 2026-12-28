module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Survey

/-! # Varying one layer in the actual two-grid insertion

The surviving labels, including their finite subtype, remain the
same under the refresh. The signals and the velocities are evaluated
using the original window and the common physical coordinate system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)

theorem rotation_replaceHeight (a : Bool) (ω : Sample) (η : Height.Label) :
    (replaceHeight a ω η).1 = ω.1 := by
  cases a <;> rfl

theorem patch_replaceHeight (a : Bool) (ω : Sample) (η : Height.Label) (k : Label) :
    N.patch (replaceHeight a ω η) k = N.patch ω k := by
  ext i
  rw [N.mem_patch,N.mem_patch,N.larger_mem,N.larger_mem]
  simp only [N.point_replaceHeight,priority_replaceHeight]

def varying (ω : Sample) (a : Bool) (x : Profile) (i : Label) : ℝ :=
  if i.1 = a then x i.2 else N.height ω i

theorem varying_measurable (ω : Sample) (a : Bool) (i : Label) :
    Measurable fun x => N.varying ω a x i := by
  unfold varying
  split
  · exact measurable_pi_apply _
  · exact measurable_const

def family (ω : Sample) (k : Label) (a : Bool) (S : Finset Label) : Family ↥S where
  signal x u := W.channel ν r N.k (N.length u.1.val.1) ω.1 (N.varying ω a x u.1)
    (N.point ω u.1) none u.2
  velocity x i b c := N.factor k i b • W.channel ν r N.k (N.length i.val.1) ω.1
    (N.varying ω a x i) (N.point ω i) (some b) c
  measurable_signal u := W.measurable_channel ν r N.k (N.length u.1.val.1)
    (g := fun _ => ω.1) (z := fun _ => N.point ω u.1) measurable_const
    (N.varying_measurable ω a u.1) measurable_const none u.2
  measurable_velocity i b c := measurable_const.mul
    (W.measurable_channel ν r N.k (N.length i.val.1)
      (g := fun _ => ω.1) (z := fun _ => N.point ω i) measurable_const
      (N.varying_measurable ω a i) measurable_const (some b) c)

theorem family_signal (ω : Sample) (k : Label) (a : Bool) (j : ↥(N.patch ω k))
    (x : Profile) (c : Fin 2) :
    (N.family W ν r ω k a (insert k (N.patch ω k))).signal x (N.insertEquiv ω k (some j),c) =
      (N.family W ν r ω k a (N.patch ω k)).signal x (j,c) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
