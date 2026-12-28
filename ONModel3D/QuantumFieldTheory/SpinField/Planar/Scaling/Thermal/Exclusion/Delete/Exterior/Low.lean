module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Coherence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Strong

/-! For bottom dimension at most three, five positive stress orders
suffice simultaneously for uniform comparison and for mixed decay.
At the adjoint end only one signed scalar measurement per plane is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Board Family sample Window constant constant_pos)
open Detection.Positive.Axial (conjugate shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (Resolution)

variable {ι : Type*} {u : Ultrafilter ι} {N : ι → ℕ} {P : Fiber} {χ : P.Charge}
    {q : Fin 3} {B L M R s : ℝ} {x : Resolution P} {D : P.E →L[ℝ] P.E}
    {C : ℝ → Frame P (u : Filter ι)}

theorem Integrals.low {Y : ℕ → ι → Wall.Observable}
    (ht : Current.BoundedTwist) (hd : 0 ≤ P.bottom χ) (hu : P.bottom χ ≤ 3)
    (hc : 0 < L) (hn : Tendsto N ↑u atTop)
    (hw : ∀ᶠ j in atTop, Window ↑u N (Y j) (Detection.Positive.Axial.width j) (P.bottom χ) L)
    (hb : ∀ᶠ j in atTop, Matches P χ ↑u N (Y (j+1)) (Y j) (Detection.Positive.Axial.width j) B)
    (hr : 32 < R) (hm : 1 ≤ M)
    (h : Integrals ↑u atTop N q Detection.Positive.Axial.width Y (P.bottom χ) R M 4) :
    Compare ↑u atTop N (translated q N Detection.Positive.Axial.width (P.bottom χ) Y)
      (P.bottom χ) ∧
    ∃ A > (0:ℝ), Decay ↑u atTop N (translated q N Detection.Positive.Axial.width (P.bottom χ) Y)
      (P.bottom χ) A R := by
  rw [unit_width] at hw hb h ⊢
  refine ⟨h.compare_width (n := 3) ht hd ?_ hc hn zero_lt_one hw hb hr hm,
    h.dyadic ht hd ?_ hc hn zero_lt_one hw hb hr hm⟩
  · exact_mod_cast hu
  exact_mod_cast (hu.trans (by norm_num : (3:ℝ) ≤ 4))

theorem measured_low {K : Family N Detection.Positive.Axial.width}
    (ht : Current.BoundedTwist) (hd : 0 ≤ P.bottom χ) (hu : P.bottom χ ≤ 3)
    (hn : Tendsto N ↑u atTop) (hx : P.project χ (x.state 0) = x.state 0)
    (hl : 0 ≤ L) (hp : Detection.Positive.Preparation P χ ↑u atTop N Detection.Positive.Axial.width (conjugate K) L)
    (hv : ∀ᶠ j in atTop, Measured C x D s (Board.adj (K j)))
    (hr : 32 < R) (hm : 1 ≤ M)
    (h : Integrals ↑u atTop N 2 Detection.Positive.Axial.width
      (sample (conjugate K)) (P.bottom χ) R M 4) :
    Compare ↑u atTop N (shifted N K (P.bottom χ)) (P.bottom χ) ∧
    ∃ A > (0:ℝ), Decay ↑u atTop N (shifted N K (P.bottom χ)) (P.bottom χ) A R :=
  h.low ht hd hu (constant_pos _ hl) hn
    (hp.window hn (.of_forall Detection.Positive.Axial.width_pos)) (matches_adj hn hd hx hv) hr hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
