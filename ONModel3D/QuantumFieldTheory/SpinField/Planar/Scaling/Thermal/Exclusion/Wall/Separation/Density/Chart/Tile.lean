module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Patches
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Frame
import Mathlib.Tactic.FinCases

/-! Each axis has a lower cap, a middle interval and an upper cap.
The central product is absent because every observed site lies on a face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Critical StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

/-- The points strictly outside the central cube of radius two in the rescaled unit. -/
def exterior (q : ℕ) : Set (Point 2) := {y | ∃ i, 2 < (q:ℝ)*|y i|}

abbrev Tile := {a : Fin 3 → Fin 3 // ∃ j, a j ≠ 1}

def low {R : Type} [Ring R] (n w : R) (i : Fin 3) :=
  if i = 0 then -(4*n+w) else if i = 1 then -(3*n-3*w) else 3*n+3*w

def high {R : Type} [Ring R] (n w : R) (i : Fin 3) :=
  if i = 0 then -(3*n+3*w) else if i = 1 then 3*n-3*w else 4*n+w

def corners (n w : ℤ) (i : Tile) : Site × Site :=
  (fun k => low n w (i.val k),fun k => high n w (i.val k))

def patch (n w : ℤ) (i : Tile) : Set Site := ↑(rect (corners n w i))

def surround (n w : ℤ) (i : Tile) : Finset Site :=
  rect (fun k => low n w (i.val k)-w,fun k => high n w (i.val k)+w)

variable {x : Site} {n w : ℤ} {i j : Tile}

theorem mem_patch : x ∈ patch n w i ↔
    ∀ k, low n w (i.val k) ≤ x k ∧ x k ≤ high n w (i.val k) :=
  mem_rect

theorem mem_surround : x ∈ surround n w i ↔
    ∀ k, low n w (i.val k) - w ≤ x k ∧ x k ≤ high n w (i.val k) + w :=
  mem_rect

theorem apart_axis {a b : Fin 3} {v : ℤ} (hw : 1 ≤ w)
    (ha : low n w a ≤ v ∧ v ≤ high n w a)
    (hb : low n w b - w ≤ v ∧ v ≤ high n w b + w) : a = b := by
  fin_cases a <;> fin_cases b <;> simp [low,high] at ha hb ⊢ <;> omega

theorem separated (hw : 1 ≤ w) :
    Separated (surround n w) (patch n w) where
  contains _ _ hx := mem_surround.mpr fun k => by
    have hk := mem_patch.mp hx k
    omega
  misses i j hj := Set.disjoint_left.mpr fun _ hx hy => hj
    (Subtype.ext (funext fun k => apart_axis hw (mem_patch.mp hx k) (mem_surround.mp hy k)))

theorem outside_axis (hw : 1 ≤ w) (hn : 32*w ≤ n) (i : Tile) :
    ∃ k : Fin 3, (∀ x ∈ collar (surround n w i), 2*n ≤ x k) ∨
      (∀ x ∈ collar (surround n w i), x k ≤ -(2*n)) := by
  obtain ⟨k,hk⟩ := i.property
  have h (x : Site) (hx : x ∈ collar (surround n w i)) :
      low n w (i.val k) - w - 1 ≤ x k ∧ x k ≤ high n w (i.val k) + w + 1 := by
    rcases hx with hx|hx
    · have he := mem_surround.mp hx k
      omega
    exact Recovery.Block.Cover.margin (Finset.mem_sdiff.mp hx).1 k
  refine ⟨k,?_⟩
  rcases (by omega : i.val k = 0 ∨ i.val k = 2) with hi | hi
  · right
    intro z hz
    have he := (h z hz).2
    simp [hi,high] at he
    omega
  left
  intro z hz
  have he := (h z hz).1
  simp [hi,low] at he
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
