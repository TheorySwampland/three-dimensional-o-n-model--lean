module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Mesh

/-! One height average controls every retained physical site
and each of the auxiliary crops used for the rigid motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change

open Response.Annulus (Budget)

namespace Panel

variable {s : Panel} {D : ℝ} {L : ℕ} {A : Stokes.Potential}
    {v : Fin s.m → Point 2} {R : Finset Site}

theorem Valid.dimension (hs : s.Valid) : Grid.dimension s.Label ≤ total s.N.k s.m s.d s.h :=
  Shell.dimension s.N s.m hs.fraction hs.size hs.positive

theorem Available.design (hs : s.Available D L) (h : s.Domain A v R)
    (l : Fin s.m → Fin 2) (c : ℝ) :
    ∃ F, Budget F (total s.N.k s.m s.d s.h * (6 * s.E)) ∧ ∀ η,
      Rigid.Design (s.view η) s.ν (mesh s.n) (carrier s.d) (marks _ l)
        s.h (rate s.W s.N.k) (budget s.W s.N.k) c
        (total s.N.k s.m s.d s.h) (Price.span s.d) (s.h*s.M) (F η)
          (motionPrice (rate s.W s.N.k) (budget s.W s.N.k) c s.m L) ∧
      ∀ i, Rigid.Paid s.ν (mesh s.n) s.h (F η) ((h.refresh η).plan s.ν s.z s.W i) := by
  have cost (j : s.Label) : ∃ f, Budget f (6 * s.E) ∧ ∀ η E, f η ≤ E →
      s.Row j l c L η E ∧ Rigid.Paid s.ν (mesh s.n) s.h E
        ((h.refresh η).plan s.ν s.z s.W j) := by
    obtain ⟨f,hf,h₁⟩ := hs.row j l c
    obtain ⟨g,hg,h₂⟩ := h.paid hs.toValid j
    refine ⟨_, (hf.add hg).mono (by linarith), ?_⟩
    intro η E he
    exact ⟨h₁ η E ((le_add_of_nonneg_right (hg.nonneg η)).trans he),
      h₂ η E ((le_add_of_nonneg_left (hf.nonneg η)).trans he)⟩
  choose f hf hp using cost
  have hd := hs.toValid.dimension
  refine ⟨_, (Budget.sum hf).mono (mul_le_mul_of_nonneg_right
    ((Grid.card_le_dimension _).trans hd) (mul_nonneg (by norm_num) hs.nonneg)), ?_⟩
  intro η
  have ht (j : s.Label) := hp j η _ (Budget.term hf η j)
  refine ⟨?_, fun j => (ht j).2⟩
  exact ⟨hs.fraction, hs.toValid.size, rate_pos .., one_le_budget ..,
    hd, Price.span_one hs.positive,
    positions (hs.toValid.phaseIn η) hs.lattice hs.fraction hs.toValid.size hs.positive
      hs.length hs.points s.W s.ν s.z,
    table_bounds hs.setting _ _ _ _, inside s.ν s.z s.W hs.lattice hs.fraction hs.length _ _ _,
    hs.toValid.width, hs.toValid.room, fun _ => Support.shell_room hs.fraction hs.large,
    fun j hj => ((ht j).1 hj).1, fun j hj => ((ht j).1 hj).2⟩

end Panel

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
