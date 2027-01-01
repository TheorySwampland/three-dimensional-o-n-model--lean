module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Complete

/-! Use the dual-test complex space at every active support. The
real slice is isometric for the maximum of the rooted sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type} (G : Finset X → Type)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]

open Acceleration.Scalar (Hull embed real_embed embed_norm decompose)

def form : Form G where
  H s := Hull (G s)
  put s := embed (G s)
  get s := Acceleration.Scalar.real (G s)
  im s := Acceleration.Scalar.imag (G s)
  unit s := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (embed_norm (E := G s) x).le.trans_eq (one_mul _).symm
  cost s := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (Acceleration.Scalar.real_norm (E := G s) x).trans_eq (one_mul _).symm
  left _ := real_embed
  split _ := decompose

instance complete_form [∀ s, CompleteSpace (G s)] (s) : CompleteSpace ((form G).H s) :=
  inferInstanceAs (CompleteSpace (Hull (G s)))

variable (c : Canvas X)

abbrev complex := ↥(c.space ℂ (form G).H)
abbrev extend := (form G).extend c
abbrev real := (form G).project c
abbrev imag := (form G).imaginary c

theorem project (v : ↥(c.space ℝ G)) : c.real G (c.extend G v) = v :=
  (form G).recover c v

variable [Fintype X]

theorem extend_bound : ‖c.extend G‖ ≤ 1 := (form G).extend_bound c

theorem real_bound : ‖c.real G‖ ≤ 1 := (form G).project_bound c

theorem extend_norm (v : ↥(c.space ℝ G)) : ‖c.extend G v‖ = ‖v‖ :=
  (form G).extend_norm c v

theorem real_norm (v : c.complex G) : ‖c.real G v‖ ≤ ‖v‖ :=
  (form G).project_norm c v

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
