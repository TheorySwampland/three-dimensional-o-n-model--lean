module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Palm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Plan

/-! Integrate the finite-cell comparison first in the refreshed
height, then in the common rotation and phase. -/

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

open Filter
open Response.Annulus (Budget charge)

def price (W : Grid.Window) (k m : ℕ) (d h K β M : ℝ) : ℝ :=
  2 * Rigid.constant (rate W k) (budget W k) m * K * Price.span d ^ 6 *
    (Grid.Net.capacity k * (d + 4) ^ 3 + 2 * m) ^ 9 * h⁻¹ ^ (30 + 4*m) *
      Real.exp (-(Rigid.decay β * M))

theorem average (P : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ M in atTop, ∀ {s : Panel} {D K : ℝ} {L : ℕ} {A : Stokes.Potential}
      {v : Fin s.m → Point 2} {R : Finset Site},
      s.E = charge P β M → M ≤ (L : ℝ) →
      s.Available D L → s.Domain A v R → Supported A s.d →
      0 < K → (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (A i j) y‖ ≤ K) →
      ∀ l : Fin s.m → Fin 2, Integrable (s.error A v R l) Height.law.toMeasure →
      (∫ η, s.error A v R l η ∂Height.law.toMeasure) ≤ price s.W s.N.k s.m s.d s.h K β M := by
  filter_upwards [Rigid.mesh_price P hβ] with M hm s D K L A v R he hL hs hd ho hK ha l hi
  obtain ⟨F,hF,hb⟩ := hs.price hd ho hK ha l
  rw [he, charge, total] at hF
  have h₁ := (Grid.one_le_dimension s.Label).trans hs.toValid.dimension
  unfold total at h₁
  have hcost := hm (a := rate s.W s.N.k) (B := budget s.W s.N.k)
    (m := s.m) (R := Price.span s.d) hK.le hs.fraction h₁ hL hF
  exact (integral_mono hi hcost.integrable hb).trans hcost.mean

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
