module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The chart correction of a finite primitive. The information
against a fixed exterior gives the same normalization for every
interior region. Only the edge of each small window survives a
comparison of two grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable [Fintype ι] {A B : Finset ι} {t r e : Finset ι → ℝ} {u : ℝ}

/-- Here t is the local primitive with relative entropies, r the
relative entropy and e the difference of ordinary informations
against the exterior of the chart. -/
def corrected (t r e : Finset ι → ℝ) (S : Finset ι) :=
  (edge (t-r) S + e S) / 2 + r S

theorem corrected_eq (t r e : Finset ι → ℝ) (S : Finset ι) :
    2 * corrected t r e S =
      edge t S + (e S + r S + r univ - r Sᶜ) + r ∅ := by
  rw [corrected,edge_sub,Pi.sub_apply,edge_eq r]
  ring

theorem four_corrected (hu : Disjoint U A) (hv : Disjoint U B) (ha : Disjoint A B)
    (he : four e U A B = four (t-r) U A B - four (t-r) (rest U A B) A B) :
    four (corrected t r e) U A B = four t U A B := by
  have hh := four_edge (t-r) hu hv ha
  rw [four_sub] at he hh
  simp only [four,corrected] at he hh ⊢
  linarith only [hh,he]

theorem shell_corrected (hu : Disjoint U A)
    (he : 2 * u =
      four (t-r) U A (U ∪ A)ᶜ + four (t-r) ∅ A (U ∪ A)ᶜ +
        e A + e (U ∪ A) - e U) :
    corrected t r e A + corrected t r e (U ∪ A) - corrected t r e U =
      u + r A + r (U ∪ A) - r U := by
  rw [← shell_edge (t-r) hu] at he
  unfold corrected
  linarith only [he]

theorem corrected_empty (he : e ∅ = 0) :
    corrected t r e ∅ = r ∅ := by
  rw [corrected,edge,four_zero,he]
  ring

theorem corrected_sub (f g r e : Finset ι → ℝ) (S : Finset ι) :
    2 * (corrected f r e S - corrected g r e S) = edge (f-g) S := by
  rw [mul_sub,corrected_eq,corrected_eq,edge_sub,Pi.sub_apply]
  ring

theorem Grid.adjacent (p q : Grid ι) (f r e : Finset ι → ℝ) (S : Finset ι) :
    2 * (corrected (p.energy f) r e S - corrected (q.energy f) r e S) =
      edge (q.project (p.energy f)) S - edge (p.project (q.energy f)) S := by
  rw [corrected_sub,p.compare q,edge_sub,Pi.sub_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
