module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Telescoping the right history after the first left success
visits only separated pairs. The terminal rectangles are kept
whole, so no coupling of overlapping bond tables is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

variable {U V : Finset Site} {F G : Pair} {μ : Spatial.Law}
    {l : ℕ} {D : ℝ} {L : Track U} {R : Track V}

theorem Witness.scan_right (h : Witness U V F G)
    (hcell : ∀ i j : ℕ, i+j < l →
      value μ F G (row (L.hit i)) (row (R.hit j)) ≤ D)
    (hend : ∀ i j : ℕ, i+j = l →
      value μ F G (row (L.hit i)) (row (R.live j)) ≤ D)
    (i j d : ℕ) (hd : i+j+d = l) :
    value μ F G (row (L.hit i)) (row (R.live j)) ≤ ((d:ℝ)+1)*D := by
  induction d generalizing j with
  | zero => simpa using hend i j hd
  | succ d ih =>
    rw [R.split j,h.add_right μ (row_continuous _) (row_continuous _) (row_continuous _)]
    refine (add_le_add (ih (j+1) (by omega)) (hcell i j (by omega))).trans_eq ?_
    push_cast
    ring

theorem Witness.scan_left (h : Witness U V F G)
    (hD : 0 ≤ D)
    (hcell : ∀ i j : ℕ, i+j < l →
      value μ F G (row (L.hit i)) (row (R.hit j)) ≤ D)
    (hend : ∀ i j : ℕ, i+j = l →
      value μ F G (row (L.hit i)) (row (R.live j)) ≤ D)
    (hlast : value μ F G (row (L.live l)) (row (R.live 0)) ≤ D)
    (i d : ℕ) (hd : i+d = l) :
    value μ F G (row (L.live i)) (row (R.live 0)) ≤ ((d:ℝ)+1)^2*D := by
  induction d generalizing i with
  | zero =>
    rw [Nat.add_zero] at hd
    subst i
    simpa only [Nat.cast_zero,zero_add,one_pow,one_mul] using hlast
  | succ d ih =>
    rw [L.split i,h.add_left μ (row_continuous _) (row_continuous _) (row_continuous _)]
    refine (add_le_add (ih (i+1) (by omega))
      (h.scan_right hcell hend i 0 (d+1) (by omega))).trans ?_
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hD,hD]

theorem Witness.stop (h : Witness U V F G)
    (hD : 0 ≤ D)
    (hcell : ∀ i j : ℕ, i+j < l →
      value μ F G (row (L.hit i)) (row (R.hit j)) ≤ D)
    (hend : ∀ i j : ℕ, i+j = l →
      value μ F G (row (L.hit i)) (row (R.live j)) ≤ D)
    (hlast : value μ F G (row (L.live l)) (row (R.live 0)) ≤ D) :
    (∫ σ, F σ σ ∂μ.toMeasure) + (∫ σ, ∫ τ, G σ τ ∂μ.toMeasure ∂μ.toMeasure) ≤
      ((l:ℝ)+1)^2*D := by
  have hb := h.scan_left hD hcell hend hlast 0 l (Nat.zero_add _)
  rwa [Track.live,Track.live,row_all,row_all,h.initial] at hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
