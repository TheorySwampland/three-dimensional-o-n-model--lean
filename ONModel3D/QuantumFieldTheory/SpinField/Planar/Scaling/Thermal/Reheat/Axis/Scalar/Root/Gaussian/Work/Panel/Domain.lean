module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Panel.Base

/-! Pay for every retained lattice cell in the active region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Stress.Fixed.Construction.Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)
open Response
open Selection.Observation.Estimate.Discrete.Change
open Response.Annulus (Budget)
open Equator.Trace.Source.Local.Report.External.Shell (Panel)
open Equator.Trace.Source.Local.Report.External (carrier Frame Region anchored labels trim)

variable {τ : ℝ}
open Equator.Trace.Source.Local.Report.External.Shell.Panel (Q)

variable {s : Panel} {A : Stokes.Potential} {v : Fin s.m → Point 2}
    {R : Finset Site} {K : ℕ}

theorem Valid.domain (hs : Valid τ s) (hd : s.d = (K : ℝ) / s.n) (hr : R ⊆ box K)
    (hg : Region A s.x v s.n (s.h*s.M) R) : s.Domain A v R := by
  constructor
  · unfold Q
    rw [hd]
    exact Frame.of_box hs.phase hs.lattice hs.fraction hs.length hs.depth hs.small hg hr
  intro a ha
  change ‖(mesh s.n).val • Grid.embed a‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (mesh s.n).property.le, Grid.norm_embed,
    Response.mesh_val hs.lattice, hd, div_eq_mul_inv, mul_comm (K : ℝ)]
  exact mul_le_mul_of_nonneg_left (mem_box_norm.mp (hr ha)) (by positivity)

theorem paid (h : s.Domain A v R) (hs : Valid τ s) (j : s.Label) :
    ∃ f, Budget f s.E ∧ ∀ η E, f η ≤ E →
      Rigid.Paid s.ν (mesh s.n) s.h E ((h.refresh η).plan s.ν s.z s.W j) := by
  rcases j with j|i
  · let a := s.N.anchor s.w (s.b,j.val)
    by_cases ha : a ∈ R
    · let f := h.frame.cover a ha j.val (anchored s.N s.b s.w _)
      let U (η : Height.Label) := localTable s.ν s.W (Grid.heights s.N.k s.N.D)
        s.N.k s.n s.h s.M a (s.N.cellRecord s.b a (s.fresh η,j.val))
      have ht : s.Crop (.inl j) (labels s.m f) U := by
        intro η
        have hi : j.val ∈ s.N.single (s.fresh η) a s.b :=
          (s.N.wide_frame _ s.b).mem_labels.mpr (s.anchor η j.val)
        exact trim s.ν s.z s.W hs.lattice hs.fraction hs.length hs.depth hi f
          (h.frame.region.separated h.frame.radius ha hi)
      refine ⟨_, hs.localTV (h.center j ha) ht, ?_⟩
      intro η E hE
      rw [Frame.plan]
      split
      next hr =>
        constructor
        · let hi := anchored s.N s.b (s.fresh η) j.val
          exact trim s.ν s.z s.W hs.lattice hs.fraction hs.length hs.depth hi
            ((h.refresh η).cover _ hr _ hi)
            (h.frame.region.separated h.frame.radius hr hi)
        · rw [s.anchor]
          exact hE
      next => exact True.intro
    refine ⟨_, Budget.zero hs.nonneg, ?_⟩
    intro η E _
    rw [Frame.plan]
    split
    next hr => rw [s.anchor] at hr; exact (ha hr).elim
    next => exact True.intro
  · exact ⟨_, Budget.zero hs.nonneg, fun _ _ _ => True.intro⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell
end
