module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Panel.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Panel.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Site.Record

/-! Aggregate the local costs and read the total thermal drift. -/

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
open Equator.Trace.Source.Local.Report.External.Shell (Panel total positions)
open Equator.Trace.Source.Local.Report.External (carrier rate budget rate_pos one_le_budget inside center Supported)

variable {τ : ℝ}
open Equator.Trace.Source.Local.Report (motionPrice)
open Equator.Trace.Source.Local.Report.External.Shell.Panel (error)

variable {s : Panel} {D : ℝ} {L : ℕ} {A : Stokes.Potential}
    {v : Fin s.m → Point 2} {R : Finset Site}

theorem Valid.dimension (hs : Valid τ s) : Grid.dimension s.Label ≤ total s.N.k s.m s.d s.h :=
  Equator.Trace.Source.Local.Report.External.Shell.dimension s.N s.m hs.fraction hs.size hs.positive

theorem Available.design (hs : Available τ s D L) (h : s.Domain A v R)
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
    obtain ⟨g,hg,h₂⟩ := paid h hs.toValid j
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
    Work.External.table_bounds hs.setting _ _ _ _, inside s.ν s.z s.W hs.lattice hs.fraction hs.length _ _ _,
    hs.toValid.width, hs.toValid.room, fun _ => Support.shell_room hs.fraction hs.large,
    fun j hj => ((ht j).1 hj).1, fun j hj => ((ht j).1 hj).2⟩

variable {K : ℝ}

theorem Available.price (hs : Available τ s D L) (h : s.Domain A v R) (ho : Supported A s.d)
    (hK : 0 < K) (ha : ∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (A i j) y‖ ≤ K)
    (l : Fin s.m → Fin 2) :
    ∃ F, Budget F (total s.N.k s.m s.d s.h * (6 * s.E)) ∧
      ∀ η, s.error A v R l η ≤
        Rigid.amplitude (rate s.W s.N.k) (budget s.W s.N.k) s.m K (Price.span s.d)
          (total s.N.k s.m s.d s.h) s.h *
          (Real.sqrt (Real.sqrt (F η)) + Real.exp (-((L:ℝ)^2) / 4)) := by
  obtain ⟨F,hF,hD⟩ := hs.design h l (center s.ν s.z (mesh s.n) s.h s.x l)
  refine ⟨F,hF,fun η => ?_⟩
  obtain ⟨ht,hp⟩ := hD η
  let f := h.refresh η
  have he := ht.power hK ha (fun _ hx => ho.motion hx)
    (fun _ _ hx _ => ho.line hx _) (f.plan s.ν s.z s.W)
    hp (f.clear s.ν s.z s.W l) f.motion
  rw [error, ← Work.External.value f hs.free s.z s.W]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell
end
