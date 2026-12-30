module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative readings which are bounded, at every level, by the wall
prediction of the sum of the old copies and a small new term. Several
levels are read at once, so the constant of the high norm is paid once
for many levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

/-- Grid steps `t`, radii `r` of the free cubes and radii `β` of the walls. -/
structure Ladder (m q : ℕ) (t r β : ℕ → ℕ) (g e : ℕ → Ω → ℝ) : Prop where
  scale : ∀ l, t (l+1) = width m*t l
  positive : ∀ l, 1 ≤ β l
  wall : ∀ l, β l ≤ r l
  spaced : ∀ l, 16*r l < t l*q
  inner : ∀ l, t l*m+β l ≤ β (l+1)
  outer : ∀ l, t l*m+r l ≤ r (l+1)
  bounded : ∀ l, IsBoundedObservable (g l)
  bounded' : ∀ l, IsBoundedObservable (e l)
  support : ∀ l, DependsOn (g l) (box (r l) : Set Site)
  support' : ∀ l, DependsOn (e l) (box (r l) : Set Site)
  nonneg : ∀ l σ, 0 ≤ g l σ
  nonneg' : ∀ l σ, 0 ≤ e l σ
  next : ∀ l σ, g (l+1) σ ≤ fromWall (β (l+1)) (gather (t l) m (g l)) σ+e (l+1) σ

theorem gather_support {t n r R : ℕ} {X : Ω → ℝ} (hX : DependsOn X (box r : Set Site))
    (h : t*n+r ≤ R) : DependsOn (gather t n X) (box R : Set Site) := by
  intro σ τ hστ
  refine sum_congr rfl fun e he => ?_
  exact shift_dependsOn hX (t • e) fun x hx => hστ x (grid_cube he h hx)

theorem wall_support {β R : ℕ} {X : Ω → ℝ} (hX : Measurable X) (hs : DependsOn X (box R : Set Site))
    (hβ : 1 ≤ β) (h : β ≤ R) : DependsOn (fromWall β X) (box R : Set Site) := by
  refine (gibbsAverage_dependsOn hX hs _).mono (Finset.coe_subset.mpr ?_)
  refine Finset.sdiff_subset.trans (Finset.union_subset (Finset.Subset.refl _) ?_)
  exact (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))

theorem wall_mono {X Y : Ω → ℝ} (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (h : ∀ σ, X σ ≤ Y σ) (β : ℕ) (σ : Ω) : fromWall β X σ ≤ fromWall β Y σ :=
  integral_mono (hX.integrable _) (hY.integrable _) h

theorem wall_add {X Y : Ω → ℝ} (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (β : ℕ) (σ : Ω) : fromWall β (fun τ => X τ+Y τ) σ = fromWall β X σ+fromWall β Y σ :=
  integral_add (hX.integrable _) (hY.integrable _)

/-- The accumulated new terms after `j+1` levels. -/
def rest (m : ℕ) (t β : ℕ → ℕ) (e : ℕ → Ω → ℝ) (l : ℕ) : ℕ → Ω → ℝ
  | 0 => e (l+1)
  | j+1 => fun σ => fromWall (β (l+j+2)) (gather (t (l+j+1)) m (rest m t β e l j)) σ+e (l+j+2) σ

namespace Ladder

variable {m q : ℕ} {t r β : ℕ → ℕ} {g e : ℕ → Ω → ℝ} (h : Ladder m q t r β g e)
include h

theorem scale_iterate (l j : ℕ) : t (l+j+1) = width (extent m j)*t l := by
  induction j with
  | zero => exact h.scale l
  | succ j ih =>
    rw [← Nat.add_assoc,h.scale,ih,width_extent,width_extent,pow_succ _ (j+1)]
    ring

theorem outer_iterate (l j : ℕ) : t l*extent m j+r l ≤ r (l+j+1) := by
  induction j with
  | zero => exact h.outer l
  | succ j ih =>
    have h₁ := h.outer (l+j+1)
    rw [h.scale_iterate l j] at h₁
    refine le_trans ?_ h₁
    change t l*(m*width (extent m j)+extent m j)+r l ≤ _
    calc
      _ = width (extent m j)*t l*m+(t l*extent m j+r l) := by ring
      _ ≤ _ := Nat.add_le_add_left ih _

theorem rest_bounded (l j : ℕ) : IsBoundedObservable (rest m t β e l j) := by
  induction j with
  | zero => exact h.bounded' _
  | succ j ih => exact ((gather_bounded _ m ih).gibbsAverage _).add (h.bounded' _)

theorem rest_nonneg (l j : ℕ) (σ : Ω) : 0 ≤ rest m t β e l j σ := by
  induction j generalizing σ with
  | zero => exact h.nonneg' _ σ
  | succ j ih => exact add_nonneg (integral_nonneg fun τ => sum_nonneg fun _ _ => ih _) (h.nonneg' _ σ)

theorem rest_support (l j : ℕ) : DependsOn (rest m t β e l j) (box (r (l+j+1)) : Set Site) := by
  induction j with
  | zero => exact h.support' _
  | succ j ih =>
    have h₁ := wall_support (gather_bounded (t (l+j+1)) m (h.rest_bounded l j)).1
      (gather_support ih (h.outer (l+j+1))) (h.positive (l+j+2)) (h.wall (l+j+2))
    exact fun σ τ hστ => congrArg₂ (· + ·) (h₁ hστ) (h.support' (l+j+2) hστ)

theorem iterate (l j : ℕ) (σ : Ω) : g (l+j+1) σ ≤
    fromWall (β (l+j+1)) (gather (t l) (extent m j) (g l)) σ+rest m t β e l j σ := by
  induction j generalizing σ with
  | zero => exact h.next l σ
  | succ j ih =>
    let X := gather (t l) (extent m j) (g l)
    have hX : IsBoundedObservable X := gather_bounded _ _ (h.bounded l)
    have hG : IsBoundedObservable (fromWall (β (l+j+1)) X) := hX.gibbsAverage _
    have hE := h.rest_bounded l j
    have h₁ : fromWall (β (l+j+2)) (gather (t (l+j+1)) m (g (l+j+1))) σ ≤
        fromWall (β (l+j+2)) (gather (t (l+j+1)) m (fromWall (β (l+j+1)) X)) σ+
          fromWall (β (l+j+2)) (gather (t (l+j+1)) m (rest m t β e l j)) σ := by
      rw [← wall_add (gather_bounded _ m hG) (gather_bounded _ m hE)]
      refine wall_mono (gather_bounded _ m (h.bounded _))
        ((gather_bounded _ m hG).add (gather_bounded _ m hE)) (fun τ => ?_) _ σ
      change gather _ m _ τ ≤ gather _ m _ τ+gather _ m _ τ
      unfold gather
      rw [← sum_add_distrib]
      exact sum_le_sum fun e _ => ih _
    rw [gather_wall hX (h.positive _) (h.inner _),h.scale_iterate l j,gather_gather] at h₁
    refine (h.next (l+j+1) σ).trans ?_
    rw [h.scale_iterate l j] at *
    change _ ≤ fromWall (β (l+j+2)) (gather (t l) (combine m (extent m j)) (g l)) σ+
      (fromWall (β (l+j+2)) (gather (t (l+j+1)) m (rest m t β e l j)) σ+e (l+j+2) σ)
    rw [h.scale_iterate l j]
    linarith only [h₁]

end Ladder
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
