module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Design

/-! Compare the true derivative of the radial magnetic word and
the translated cell sum. All choices of posterior labels have
been eliminated before integrating over the public heights. -/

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

def drift (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (h : ℝ) {m : ℕ}
    (x v : Fin m → Point 2) (l : Fin m → Fin 2) : ℝ :=
  ∑ i, ∫ σ, variation z (mesh n) h x l v i σ ∂ν.toMeasure

namespace Panel

variable {s : Panel} {D K : ℝ} {L : ℕ} {A : Stokes.Potential}
    {v : Fin s.m → Point 2} {R : Finset Site}

def error (s : Panel) (A : Stokes.Potential) (v : Fin s.m → Point 2) (R : Finset Site)
    (l : Fin s.m → Fin 2) (η : Height.Label) :=
  |drift s.ν s.z s.n s.h s.x v l -
    recorded s.N s.b s.ν s.W s.n s.h s.M A R (product s.z (mesh s.n) s.h s.x l) (s.fresh η)|

theorem Available.price (hs : s.Available D L) (h : s.Domain A v R) (ho : Supported A s.d)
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
  rw [error, ← f.value hs.free s.z s.W]
  exact he

end Panel

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
