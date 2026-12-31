module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Inner
import Mathlib.Tactic.Linarith

/-! Rescale raw centers using a single common distance factor.
Neighborhoods fit in the deletion boxes and the separation
retains enough slack for integer radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Shield.Lattice (Mesh Space)
open Critical (mem_box_norm)
open Frontier (Region)
open scoped Classical

variable {T I : Type} {t : T} {L : Frontier.Layout T} {r₀ k : ℕ} {d c : ℝ}

structure ScaleMap (G : Mesh T d k) (c : ℝ) (r₀ : ℕ) where
  loc : Site → Space
  x : T → Site
  radius : T → ℕ
  positive : 0 < c
  metric : ∀ x y, dist (loc x) (loc y) = c * dist x y
  center : ∀ i, loc (x i) = G.center i
  ample : ∀ i, r₀ ≤ radius i
  near : ∀ i, 2*G.width i ≤ c*radius i
  far : ∀ i, c*radius i ≤ 3*G.width i

namespace ScaleMap

variable {M : Mesh T d k} (p : ScaleMap M c r₀)

theorem inner {j : Site} (h : dist (M.center t) (p.loc j) ≤ 2*M.width t) :
    j - p.x t ∈ box (p.radius t) := by
  rw [mem_box_norm,← dist_eq_norm,dist_comm]
  apply le_of_mul_le_mul_left _ p.positive
  rw [← p.metric,p.center]
  exact h.trans (p.near _)

def region (hl : ∀ i j, L.apart i j → M.apart i j)
    (R : T → Finset I) (hp : ∀ i j, L.apart i j → Disjoint (R i) (R j)) :
    Region L I r₀ where
  x := p.x
  radius := p.radius
  marks := R
  ample := p.ample
  apart := by
    intro i j hij
    apply lt_of_mul_lt_mul_left _ p.positive.le
    have he := hl _ _ hij
    unfold Mesh.apart at he
    rw [← p.metric,p.center,p.center]
    have hu := p.far i
    have hv := p.far j
    unfold Mesh.width at hu hv
    linarith only [hu,hv,he,mul_pos (zero_lt_one.trans_le M.large) (M.positive i),
      mul_pos (zero_lt_one.trans_le M.large) (M.positive j)]
  separate := hp

end ScaleMap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
