module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Merge
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Detour
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Trace
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Bulk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The square sum of a function over the retained sites of a slab, for a single
environment, continuity/strip-tail.md (5) and (6). In every tile the trace
inequality is applied to the function read at the representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Retain (HasReach obstacle kept agent)
open Stiffness.Geometry (cube mem_cube bondsIn mem_bondsIn slab Tame traceConst slope)
open scoped Classical

variable {N : ℕ+} {β C t T Λ m ε : ℝ} {E : Axes N} {n : ℕ} {η : SpinConfiguration N}

/-- The tile with the index z. -/
def tile (R : ℕ) (z : Site) : Finset Site := cube ((R:ℤ) • z) R

/-- The sites within distance b of a tile. -/
def halo (R b : ℕ) (z : Site) : Finset Site := (tile R z).biUnion fun x => move x (box b)

/-- The average of the third power of the squared weights over a tile. -/
def burden (β : ℝ) (E : Axes N) (t : ℝ) (R : ℕ) (z : Site) (η : SpinConfiguration N) : ℝ :=
  (∑ e ∈ bondsIn (tile R z), (Retain.weight (obstacle β E t η η) e ^ 2) ^ 3) / (R:ℝ) ^ 3

/-- The function read at the representatives. -/
def moved (β : ℝ) (E : Axes N) (t : ℝ) (η : SpinConfiguration N) (u : Site → ℝ) (x : Site) : ℝ :=
  u (agent (obstacle β E t η η) x)

/-- The environments which are regular near a region Ω and in the tiles S for the function u. -/
structure Fair (β : ℝ) (E : Axes N) (t m : ℝ) (R b : ℕ) (Ω S : Finset Site) (u : Site → ℝ)
    (η : SpinConfiguration N) : Prop where
  near : ∀ x ∈ Ω, agent (obstacle β E t η η) x ∈ move x (box b)
  light : ∀ x ∈ Ω, ∀ k, Retain.weight (obstacle β E t η η) (x, k) ≤ b
  small : ∀ x ∈ Ω, |u x| ≤ b
  level : ∀ z ∈ S, m / 2 < level β E ((R:ℤ) • z) R η

theorem dist_tile {R : ℕ} {z x y : Site} (hx : x ∈ tile R z) (hy : y ∈ tile R z) : dist x y ≤ R := by
  rw [dist_pi_le_iff (Nat.cast_nonneg _)]
  intro j
  have h1 := mem_cube.mp hx j
  have h2 := mem_cube.mp hy j
  rw [Int.dist_eq]
  have h3 : |x j - y j| ≤ (R:ℤ) := abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  exact_mod_cast h3

/-- The parameters of the estimate which are the same in all tiles. -/
structure IsReady (β C t : ℝ) (E : Axes N) (n : ℕ) (η : SpinConfiguration N) : Prop where
  site : ∀ (u : Site → ℝ) (i : Site) (k : Fin 3), (height β 0 (amplitude E.p η) i ^ 2 +
    height β 0 (amplitude E.q η) i ^ 2) * (u i - u (Span.agent β E n (i, k) η)) ^ 2 ≤
      C * Span.cost β E n i η * Span.energyAt β E n i u η
  bond : ∀ (u : Site → ℝ) (i : Site), ∀ e ∈ Span.near i, ∀ f ∈ Span.near i,
    (u (Span.agent β E n e η) - u (Span.agent β E n f η)) ^ 2 ≤
      C * Span.cost β E n i η * Span.energyAt β E n i u η
  tame : Tame (obstacle β E t η η)
  reach : ∀ x, HasReach (obstacle β E t η η) x
  high : ∀ x ∈ kept β E t η, t ≤ height β 0 (amplitude E.p η) x

theorem mean_tile (R : ℕ) (z : Site) (f : Site → ℝ) :
    Geometry.mean (tile R z) f = (∑ x ∈ tile R z, f x) / (R:ℝ) ^ 3 := by
  rw [Geometry.mean, tile, card_cube]
  push_cast
  rfl

/-- One tile. -/
theorem tile_le (hβ : 0 ≤ β) (hC : 0 ≤ C) (ht : 0 < t) (hT : 0 ≤ T) (hm : 0 < m) (hε : 0 ≤ ε)
    (hΛ : 0 < Λ) (hr : IsReady β C t E n η) {R b : ℕ} (hR : 1 ≤ R) (hb : 1 ≤ b) (q : ℕ) {z : Site}
    {u : Site → ℝ} (h1 : ∀ x ∈ tile R z, agent (obstacle β E t η η) x ∈ move x (box b))
    (h2 : ∀ x ∈ tile R z, |u x| ≤ b ∧ |moved β E t η u x| ≤ b)
    (h3 : m / 2 ≤ level β E ((R:ℤ) • z) R η) (i : Fin 3) (s : ℝ) :
    (∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R), moved β E t η u x ^ 2) / (R:ℝ) ^ 3 ≤
      traceConst (3/2) (m / 2) * (ε + 1 / R) *
        (2 * ((∑ x ∈ tile R z, height β 0 (amplitude E.p η) x * u x) / (R:ℝ) ^ 3) ^ 2 +
          2 * (2 * (3 * C * (20 + t⁻¹ ^ 2)) * (b * T * (2 * b + 1) ^ 3 / (R:ℝ) ^ 3) *
              ∑ y ∈ halo R b z, Span.energyAt β E n y u η +
            8 * (b:ℝ) ^ 2 * (2 * b + 1) ^ 6 / (R:ℝ) ^ 6 * crowd β E n T (halo R b z) η ^ 2) +
          Λ / R * ∑ e ∈ bondsIn (tile R z), slope (moved β E t η u) e ^ 2 /
            Retain.weight (obstacle β E t η η) e ^ 2) +
      (∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R), moved β E t η u x ^ 2) / (R:ℝ) ^ 3 *
        (burden β E t R z η / Λ ^ 3) ^ q := by
  let D := obstacle β E t η η
  let h (x : Site) := height β 0 (amplitude E.p η) x
  let v := moved β E t η u
  have hw (e : LatticeBond) : 1 ≤ Retain.weight D e := Retain.one_le_weight D e
  have hw2 (e : LatticeBond) : 0 < Retain.weight D e ^ 2 := by
    have := hw e
    positivity
  have hen (w : Site → ℝ) (i : Site) : 0 ≤ Span.energyAt β E n i w η :=
    Finset.sum_nonneg fun e _ => mul_nonneg (conductance_mem hβ E e η).1 (sq_nonneg _)
  have hS0 : 0 ≤ (∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R), v x ^ 2) / (R:ℝ) ^ 3 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hA0 : 0 ≤ burden β E t R z η :=
    div_nonneg (Finset.sum_nonneg fun e _ => pow_nonneg (hw2 e).le 3) (by positivity)
  have hτ : 0 ≤ traceConst (3/2) (m / 2) := by
    have hS := Geometry.sobolevConst_pos (p := 3/2) (by norm_num) (by norm_num)
    unfold traceConst
    positivity
  have hE0 : 0 ≤ ∑ e ∈ bondsIn (tile R z), slope v e ^ 2 / Retain.weight D e ^ 2 :=
    Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hw2 e).le
  have hH0 : 0 ≤ ∑ y ∈ halo R b z, Span.energyAt β E n y u η := Finset.sum_nonneg fun y _ => hen u y
  have hbr : 0 ≤ 2 * ((∑ x ∈ tile R z, h x * u x) / (R:ℝ) ^ 3) ^ 2 +
      2 * (2 * (3 * C * (20 + t⁻¹ ^ 2)) * (b * T * (2 * b + 1) ^ 3 / (R:ℝ) ^ 3) *
          ∑ y ∈ halo R b z, Span.energyAt β E n y u η +
        8 * (b:ℝ) ^ 2 * (2 * b + 1) ^ 6 / (R:ℝ) ^ 6 * crowd β E n T (halo R b z) η ^ 2) +
      Λ / R * ∑ e ∈ bondsIn (tile R z), slope v e ^ 2 / Retain.weight D e ^ 2 := by positivity
  by_cases hA : burden β E t R z η ≤ Λ ^ 3
  swap
  · refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hτ (by positivity)) hbr) ?_
    refine le_mul_of_one_le_right hS0 (one_le_pow₀ ?_)
    rw [one_le_div (by positivity)]
    exact (not_le.mp hA).le
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hS0 (by positivity))
  refine (tile_trace (a := (R:ℤ) • z) (n := R) (h := h) (w := fun e => Retain.weight D e ^ 2) hR hε
    (half_pos hm) hΛ.le (fun x => height_mem hβ E η x) h3 hw2 hA v i s).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (mul_nonneg hτ (by positivity))
  have hc := tile_change_le (T := T) (M := b) (P := tile R z) (U := halo R b z)
    (π := agent (obstacle β E t η η)) hβ hC ht hT (Nat.cast_nonneg b) hr.site hr.bond hen hR hb
    (by rw [tile, card_cube]; push_cast; rfl)
    (fun x hx => Finset.subset_biUnion_of_mem (fun x => move x (box b)) hx) h1
    (fun x _ => hr.high _ (Retain.agent_mem hr.tame x)) h2
  have e1 : Geometry.mean (cube ((R:ℤ) • z) R) (fun x => h x * v x) =
      (∑ x ∈ tile R z, h x * u x) / (R:ℝ) ^ 3 -
        (∑ x ∈ tile R z, h x * (u x - v x)) / (R:ℝ) ^ 3 := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    refine (mean_tile R z _).trans (congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_))
    ring
  rw [e1]
  have e2 (p r : ℝ) : (p - r) ^ 2 ≤ 2 * p ^ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (p + r)]
  exact (e2 _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc zero_le_two))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
