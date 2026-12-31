module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Grid

/-! The uncut and reflected finite grids have the same real source germ. Only individual positive windows need to enter the retained cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Reference
open Reference.Observation (Grid)
open Letter.Packet.Field.Plane (mirrorTest)
open scoped Topology

variable {I X : Type} [Fintype I] [MetricSpace X] {p : Seminorm ℝ (SpinTest 2)}
    {M : SpinTest 2 → ℝ} {A τ : ℝ} {μ : FieldLaw 2}

namespace Mesh

variable (d : Mesh I X)

def Decay (p : Seminorm ℝ (SpinTest 2)) (A τ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → ∀ i j,
    (d.grid n).size (fun a => d.link n i j a f) ≤
      A * Real.exp (-τ * (dist (d.center n i) (d.center n j) / d.radius n))

theorem real_half (h : Base Q) (L : Tilt.Calibration (d.trial Q) p M)
    (hg : Generates (line M) μ) (hd : d.Decay p A τ) (hA : 0 ≤ A) (ht : 0 < τ) :
    PositiveHalf μ := by
  refine (d.region h).positive (u := fun f : Upper => f.val)
    (v := fun f => mirrorTest f.val) L hg ?_ hA ht (d.supported h) ?_
  · filter_upwards [hd] with n hn f hf x i j
    exact ((d.grid n).response_bound (fun k => d.link n k j) i x f).trans (hn f hf i j)
  · exact fun f => .of_forall fun n i j x => d.reflected n i j x f

end Mesh

/-- The parameter may select a different finite experiment. The seminorm
and upper bound on its calibration constant are common. -/
def Experiment (Q : FieldLaw 2) (p : Seminorm ℝ (SpinTest 2))
    (C : ℝ) (G : Source) : Prop :=
  ∃ (I X : Type) (_ : Fintype I) (_ : MetricSpace X) (d : Mesh I X)
    (M : SpinTest 2 → ℝ) (L : Tilt.Calibration (d.trial Q) p M),
      L.C ≤ C ∧ (∀ f, G f =ᶠ[𝓝 0] line M f) ∧ ∃ A ≥ 0, ∃ τ > 0, d.Decay p A τ

variable {C : ℝ} {G : Source}

theorem reidentify (h : Generates G μ) (he : ∀ f, G f =ᶠ[𝓝 0] line M f) :
    Generates (line M) μ := by
  intro f
  filter_upwards [h f,he f] with t ht he'
  exact ⟨ht.1,ht.2.trans he'⟩

theorem Experiment.half (e : Experiment Q p C G) (h : Base Q) (hg : Generates G μ) :
    PositiveHalf μ := by
  obtain ⟨I,X,hI,hX,d,M,L,_,he,_,hA,_,ht,hd⟩ := e
  exact d.real_half h L (reidentify hg he) hd hA ht

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
