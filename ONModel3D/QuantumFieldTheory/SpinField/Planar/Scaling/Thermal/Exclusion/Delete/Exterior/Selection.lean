module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Row

/-! The original positive kernels and their transposes are retained.
The measurement can be selected together with any further requirements
on the signed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Board Family sample AdjointDisk)
open Detection.Positive.Axial (conjugate shifted)
open Detection.Positive.Cross (Frame Requirement Selected)

variable {ι : Type*} {N : ι → ℕ} {P : Fiber} {χ ψ : P.Charge}
    {L M R s : ℝ} {D : P.E →L[ℝ] P.E}
    {K : Family N Detection.Positive.Axial.width}

theorem selected_adj {l : Filter ι} {C : ℝ → Frame P l} {r : Requirement P l N}
    (A : AdjointDisk P χ ψ l N)
    (hk : ∀ᶠ j in atTop, Selected A r s j (K j))
    (hr : ∀ j b E, r j b E → E = D ∧ PlaneTest C b (b.conjugate b.signed) A.y E) :
    ∀ᶠ j in atTop, Measured C A.y D s (Board.adj (K j)) := by
  filter_upwards [hk] with j hj
  obtain ⟨b,E,J,T,hs,_,hy,hR,he,hT,_⟩ := hj
  obtain ⟨rfl,ht⟩ := hr j b E hR
  exact measured_adj hs he hT hy ht

theorem selected_low {u : Ultrafilter ι} {C : ℝ → Frame P (u : Filter ι)}
    {r : Requirement P (u : Filter ι) N} (A : AdjointDisk P χ ψ ↑u N)
    (ht : Current.BoundedTwist) (hd : 0 ≤ P.bottom χ) (hu : P.bottom χ ≤ 3)
    (he : P.bottom ψ = P.bottom χ) (hn : Tendsto N ↑u atTop)
    (hl : 0 ≤ L) (hp : Detection.Positive.Preparation P ψ ↑u atTop N
      Detection.Positive.Axial.width (conjugate K) L)
    (hk : ∀ᶠ j in atTop, Selected A r s j (K j))
    (hw : ∀ j b E, r j b E → E = D ∧ PlaneTest C b (b.conjugate b.signed) A.y E)
    (hr : 32 < R) (hm : 1 ≤ M)
    (h : Integrals ↑u atTop N 2 Detection.Positive.Axial.width
      (sample (conjugate K)) (P.bottom χ) R M 4) :
    Compare ↑u atTop N (shifted N K (P.bottom χ)) (P.bottom χ) ∧
    ∃ B > (0:ℝ), Decay ↑u atTop N (shifted N K (P.bottom χ)) (P.bottom χ) B R := by
  rw [← he] at hd hu h ⊢
  exact measured_low ht hd hu hn A.back hl hp (selected_adj A hk hw) hr hm h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
