module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Axis
import Mathlib.Tactic

/-! Separate the exchange outside the plane from the two signed energies
of the rotated graph, leaving a uniformly bounded local factor. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open PhaseDiagram Moderate
open Moderate.Site (reflect tilt rest others planar_bounds inner_bounds strength_nonneg)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj spinProj_apply continuous_spinProj
  coord inner_split)
open Large.Radial (slant slant_pos)
open Large.Sign (flip flip_hidden flip_other Blind)
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b)

def gap (a b : Fin N) (r t : Spin N) : ℝ :=
  ⟪(spinProj a b r).val, (spinProj a b t).val⟫_ℝ

include hab in
theorem inner_eq (r t : Spin N) : ⟪r.val, t.val⟫_ℝ =
    gap a b r t + (r.val a * t.val a + r.val b * t.val b) := by
  rw [inner_split hab]
  simp [gap, coord]

theorem turn_inner (r t : Spin N) :
    ⟪(turn hab r).val, (turn hab t).val⟫_ℝ = ⟪r.val, t.val⟫_ℝ :=
  (Five.Harmonic.eighth hab).inner_map_map _ _

theorem gap_bound (a b : Fin N) (r t : Spin N) : |gap a b r t| ≤ 1 := by
  have he (x : Spin N) : ‖(spinProj a b x).val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (spinProj a b x).property
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (he r)).trans (he t))

def localTerm (a b : Fin N) (s : ℝ) (r t : Spin N) : ℝ :=
  gap a b r t + s * planar a b t

include hab in
theorem local_bounds {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (r t : Spin N) :
    -1 ≤ localTerm a b s r t ∧ localTerm a b s r t ≤ 2 := by
  have hg := abs_le.mp (gap_bound a b r t)
  have hp := planar_bounds hab t
  unfold localTerm
  exact ⟨hg.1.trans (le_add_of_nonneg_right (mul_nonneg hs hp.1)),
    by linarith only [hg.2, mul_le_of_le_one_left hp.1 hs1, hp.2]⟩

include hab in
theorem local_reflect {k : Fin N} (hk : k = a ∨ k = b) (s : ℝ) (r t : Spin N) :
    localTerm a b s r (reflect k t) = localTerm a b s r t := by
  have he : spinProj a b (reflect k t) = spinProj a b t := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    exact Moderate.Site.reflect_other _ (by rcases hk with rfl | rfl
                                            · exact i.property.1
                                            · exact i.property.2)
  rw [localTerm, localTerm, gap, gap, he, planar, planar]
  rcases hk with rfl | rfl
  · rw [Moderate.Site.reflect_self, Moderate.Site.reflect_other _ hab.symm, neg_sq]
  · rw [Moderate.Site.reflect_self, Moderate.Site.reflect_other _ hab, neg_sq]

theorem tilt_turn (s h : ℝ) (r t : Spin N) :
    tilt a b s h (turn hab r) (turn hab t) = localTerm a b s r t +
      ((r.val a + h * slant) * t.val a + (r.val b + h * slant) * t.val b) := by
  rw [tilt, turn_inner, turn_planar, turn_first, inner_eq hab, localTerm]
  ring

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

def bonds (β : ℝ) (x : T) : Bond T → ℝ := Function.update (strength β) (.inr x) 0

def fieldAt (h : ℝ) (x : T) (i : Vertex T) : ℝ :=
  Function.update (load h) (.inr x) 0 i * slant

omit [Fintype T] [AddCommGroup T] in
theorem bonds_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : T) (e : Bond T) : 0 ≤ bonds β x e := by
  rw [bonds, Function.update_apply]
  split
  · exact le_rfl
  · exact strength_nonneg hβ _

omit [Fintype T] [AddCommGroup T] in
theorem fieldAt_nonneg {h : ℝ} (hh : 0 ≤ h) (x : T) (i : Vertex T) : 0 ≤ fieldAt h x i := by
  apply mul_nonneg _ slant_pos.le
  rw [Function.update_apply]
  split
  · exact le_rfl
  · rcases i with i | i
    · exact le_rfl
    · exact hh

variable (β : ℝ) (p : Site →+ T) (s h : ℝ) (x : T)

def base (a b : Fin N) (τ : Vertex T → Spin N) : ℝ :=
  Large.Plane.visibleExchange a b source (sink p) (bonds β x) τ + others a b s x τ

def part (a : Fin N) : (Vertex T → Spin N) → ℝ :=
  axis a source (sink p) (bonds β x) (fieldAt h x)

theorem rest_turn (τ : Vertex T → Spin N) :
    rest β p a b s h x (fun i => turn hab (τ i)) =
      base β p s x a b τ + part β p h x a τ + part β p h x b τ := by
  have hq : others a b s x (fun i => turn hab (τ i)) = others a b s x τ := by
    simp only [others, turn_planar hab]
  rw [rest, Large.Plane.energy, exchange, LeeYang.projection, hq]
  simp only [turn_inner]
  simp only [turn_first, inner_eq hab, base, Large.Plane.visibleExchange, part, axis,
    bonds, fieldAt, gap, mul_add, Finset.sum_add_distrib, mul_assoc]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
