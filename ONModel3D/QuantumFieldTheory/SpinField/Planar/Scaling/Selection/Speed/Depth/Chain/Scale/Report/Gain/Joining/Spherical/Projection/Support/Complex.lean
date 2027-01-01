module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Map
public import Mathlib.Analysis.Complex.Basic

/-! Lift a real form componentwise and control the projection back
to the real graph. The two projections need not choose bases in any
of the component spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type} (G : Finset X → Type)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]

structure Form where
  H : Finset X → Type
  [norm : ∀ s, NormedAddCommGroup (H s)]
  [complex : ∀ s, NormedSpace ℂ (H s)]
  [real : ∀ s, NormedSpace ℝ (H s)]
  [tower : ∀ s, IsScalarTower ℝ ℂ (H s)]
  put : ∀ s, G s →L[ℝ] H s
  get : ∀ s, H s →L[ℝ] G s
  im : ∀ s, H s →L[ℝ] G s
  unit : ∀ s, ‖put s‖ ≤ 1
  cost : ∀ s, ‖get s‖ ≤ 1
  left : ∀ s x, get s (put s x) = x
  split : ∀ s x, put s (get s x) + Complex.I • put s (im s x) = x

attribute [instance] Form.norm Form.complex Form.real Form.tower

namespace Form

variable {G} (p : Form G) (c : Canvas X)

def extend := c.act ℝ ℂ p.put
def project := c.act ℂ ℝ p.get
def imaginary := c.act ℂ ℝ p.im

theorem recover (v : ↥(c.space ℝ G)) : p.project c (p.extend c v) = v :=
  c.retract_act ℝ ℂ p.put p.get (fun s _ => p.left s) v

theorem read_extension (v : ↥(c.space ℝ G)) {s : Finset X} (hs : s ∈ c.live) :
    c.atSet ℂ p.H s (p.extend c v) = p.put s (c.atSet ℝ G s v) :=
  c.read_act ℝ ℂ p.put v s hs

theorem read_real (v : ↥(c.space ℂ p.H)) {s : Finset X} (hs : s ∈ c.live) :
    c.atSet ℝ G s (p.project c v) = p.get s (c.atSet ℂ p.H s v) :=
  c.read_act ℂ ℝ p.get v s hs

theorem read_imag (v : ↥(c.space ℂ p.H)) {s : Finset X} (hs : s ∈ c.live) :
    c.atSet ℝ G s (p.imaginary c v) = p.im s (c.atSet ℂ p.H s v) :=
  c.read_act ℂ ℝ p.im v s hs

theorem parts (v : ↥(c.space ℂ p.H)) :
    p.extend c (p.project c v) + Complex.I • p.extend c (p.imaginary c v) = v := by
  refine c.equal ℂ p.H fun s hs => ?_
  rw [map_add,map_smul,p.read_extension c _ hs,p.read_extension c _ hs,p.read_real c _ hs,
    p.read_imag c _ hs,p.split]

variable [Fintype X]

theorem extend_bound : ‖p.extend c‖ ≤ 1 :=
  c.norm_act ℝ ℂ p.put zero_le_one (fun s _ => p.unit s)

theorem project_bound : ‖p.project c‖ ≤ 1 :=
  c.norm_act ℂ ℝ p.get zero_le_one (fun s _ => p.cost s)

theorem project_norm (v : ↥(c.space ℂ p.H)) : ‖p.project c v‖ ≤ ‖v‖ :=
  ((p.project c).le_of_opNorm_le (p.project_bound c) v).trans_eq (one_mul _)

theorem extend_norm (v : ↥(c.space ℝ G)) : ‖p.extend c v‖ = ‖v‖ := by
  refine le_antisymm (((p.extend c).le_of_opNorm_le (p.extend_bound c) v).trans_eq (one_mul _)) ?_
  simpa only [recover] using p.project_norm c (p.extend c v)

end Form

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
