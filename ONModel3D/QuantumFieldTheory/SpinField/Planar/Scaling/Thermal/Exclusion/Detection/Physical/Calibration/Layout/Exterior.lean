module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Cover
import Mathlib.Tactic.Linarith

/-! The same exterior is exhausted by bounded annuli whose holes
remain unchanged near the interior square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout

open Set Metric
open Equator.Loop.Time.Lower.Frame (Halo)
open Equator.Loop.Time.Lower.Contact (openSquare openSquare_open squareUnion squareUnion_open squareUnion_window)
open Planar.Recovery.Plane.Contact (closure_squareUnion_subset squareUnion_mono)
open scoped Classical

variable {a t : ℝ} (ha : 0 < a)

variable {F J : Finset ℂ} {m : ℕ}

def outside (F : Finset ℂ) (t : ℝ) :=
  ((outerHalo ha).outer t \ (border ha F).hole t)ᶜ

theorem margin (ht : t ∈ Ioo (0:ℝ) 1) (hf : Cover a F) :
    (outside ha F t)ᶜ ⊆ openSquare 0 (15*a/8) := by
  rw [outside,compl_compl]
  exact fun _ hx => by
    by_contra h
    exact hx.2 (border_contains ha ht F (hf.full ⟨outer_limit ha ht hx.1,h⟩))

theorem outside_open (ht : t ∈ Ioo (0:ℝ) 1) (hf : Cover a F) :
    IsOpen (outside ha F t) := by
  apply isClosed_compl_iff.mp
  refine isClosed_of_closure_subset ?_
  have hs := (closure_mono (margin ha ht hf)).trans
    ((closure_mono (axis_le (show 15*a/8 ≤ 2*a by linarith))).trans (outer_contains ha ht))
  rw [outside,compl_compl] at hs ⊢
  intro x hx
  refine ⟨hs hx,?_⟩
  exact closure_minimal (show (outerHalo ha).outer t \ (border ha F).hole t ⊆
      ((border ha F).hole t)ᶜ from fun _ h => h.2)
      ((border ha F).hole_open t).isClosed_compl hx

theorem outside_present (ht : t ∈ Ioo (0:ℝ) 1) (hf : Cover a F) :
    (outside ha F t).Nonempty :=
  (border_present ha ht hf.inhabited).mono (fun _ hz h => h.2 hz)

theorem outside_apart (ht : t ∈ Ioo (0:ℝ) 1) (hf : Cover a F) :
    Disjoint (closure ((innerHalo ha).hole t)) (closure (outside ha F t)) := by
  have hx := ((innerHalo ha).bounds ht).2.1
  have h₁ := (hx.trans subset_closure).trans ((inner_margin ha ht).trans
    ((axis_le (show 2*(7*a/8) ≤ 2*a by linarith)).trans
      (subset_closure.trans (outer_contains ha ht))))
  have h₂ := (outer_apart ha ht hf.near).mono (hx.trans subset_closure)
    (((border ha F).bounds ht).2.1.trans subset_closure)
  refine disjoint_left.mpr fun x hx' hy => ?_
  have ho : IsOpen ((outerHalo ha).outer t \ closure ((border ha F).hole t)) :=
    ((outerHalo ha).outer_open t).sdiff isClosed_closure
  have h : x ∈ (outerHalo ha).outer t \ closure ((border ha F).hole t) :=
    ⟨h₁ hx',disjoint_left.mp h₂ hx'⟩
  have hsub : outside ha F t ⊆ ((outerHalo ha).outer t \ closure ((border ha F).hole t))ᶜ :=
    fun _ h' h'' => h' ⟨h''.1,fun hy' => h''.2 (subset_closure hy')⟩
  exact closure_minimal hsub ho.isClosed_compl hy h

theorem annex (ht : t ∈ Ioo (0:ℝ) 1) (hf : Cover a F) (hj : Extension a m J) :
    (border ha (F ∪ J)).hole t ⊆ outside ha F t ∧
      ∀ y ∈ outside ha F t \ (border ha (F ∪ J)).hole t, (m:ℝ) < ‖y‖ := by
  have hu : (border ha (F ∪ J)).hole t = (border ha F).hole t ∪ (border ha J).hole t := by
    ext z
    simp only [border,Halo.hole,squareUnion,mem_iUnion,Finset.mem_union,mem_union]
    grind
  rw [hu]
  constructor
  · intro x hx hh
    rcases hx with h|h
    · exact hh.2 h
    have hs := border_away ha hj.far ht (c := 15*a/8) (by linarith)
    have hc : x ∈ (outside ha F t)ᶜ := fun h' => h' hh
    exact disjoint_left.mp hs (margin ha ht hf hc)
      (subset_closure (((border ha J).bounds ht).2.1 (subset_closure h)))
  intro y hy
  by_contra! h
  have hmem : y ∈ closedBall 0 (m:ℝ) := by rwa [mem_closedBall,dist_zero_right]
  have hv : y ∈ openSquare 0 (2*a) := by
    by_contra hn
    exact hy.2 (.inr (border_contains ha ht J (hj.full ⟨hmem,hn⟩)))
  exact hy.1 ⟨outer_contains ha ht (subset_closure hv),fun h' => hy.2 (.inl h')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout
end
