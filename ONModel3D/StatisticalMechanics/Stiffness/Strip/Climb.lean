module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Swap
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Route
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change of a function from a site to a distant site with large heights, for a
single environment. The bonds in a box around the site join their representatives,
continuity/variable.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Geometry (linked bondsIn mem_bondsIn)

variable {N : ℕ+} {β C t : ℝ} {E : Axes N} {n : ℕ} {η : SpinConfiguration N}

theorem support_mem {A : Set Site} {x y : Site} (w : (linked A).Walk x y) (hx : x ∈ A) :
    ∀ z ∈ w.support, z ∈ A := by
  induction w with
  | nil => simp [hx]
  | cons h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih (Geometry.linked_adj.mp h).2.1 z hz

/-- The difference of a function at two sites of a box is paid by the bonds of the box. -/
theorem box_jump {x y : Site} {b : ℕ} (hy : y ∈ move x (box b)) (q : Site → ℝ) :
    (q y - q x) ^ 2 ≤ 6 * b * ∑ e ∈ bondsIn (move x (box b)), (q (target e) - q e.1) ^ 2 := by
  have hx : x ∈ move x (box b) := Span.self_mem_window
  obtain ⟨w, hw, hl⟩ := Retain.exists_route hx hy
  have h := Retain.path_jump w hw (F := bondsIn (move x (box b))) (fun e h1 h2 =>
    mem_bondsIn.mpr ⟨by exact_mod_cast support_mem w hx _ h1, by exact_mod_cast support_mem w hx _ h2⟩) q
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact_mod_cast hl

/-- A site and a site with large heights in a box around it. -/
theorem climb_sq_le (hβ : 0 ≤ β) (hC : 0 ≤ C) (ht : 0 < t)
    (h1 : ∀ (u : Site → ℝ) (i : Site) (k : Fin 3), (height β 0 (amplitude E.p η) i ^ 2 +
      height β 0 (amplitude E.q η) i ^ 2) * (u i - u (Span.agent β E n (i, k) η)) ^ 2 ≤
        C * Span.cost β E n i η * Span.energyAt β E n i u η)
    (h2 : ∀ (u : Site → ℝ) (i : Site), ∀ e ∈ Span.near i, ∀ f ∈ Span.near i,
      (u (Span.agent β E n e η) - u (Span.agent β E n f η)) ^ 2 ≤
        C * Span.cost β E n i η * Span.energyAt β E n i u η)
    (h3 : ∀ (u : Site → ℝ) (i : Site), 0 ≤ Span.energyAt β E n i u η)
    {x y : Site} {b : ℕ} (hb : 1 ≤ b) (hy : y ∈ move x (box b))
    (hty : t ≤ height β 0 (amplitude E.p η) y) (u : Site → ℝ) :
    (height β 0 (amplitude E.p η) x * (u x - u y)) ^ 2 ≤ 3 * C * (2 + t⁻¹ ^ 2 + 18 * b) *
      ∑ z ∈ move x (box b), Span.cost β E n z η * Span.energyAt β E n z u η := by
  let D (i : Site) := Span.cost β E n i η
  let e (i : Site) := Span.energyAt β E n i u η
  let q (i : Site) := u (Span.agent β E n (i, 0) η)
  let P := move x (box b)
  let S := ∑ z ∈ P, D z * e z
  have hD (i) : 0 ≤ D i := zero_le_one.trans (Span.one_le_cost hβ E n i η)
  have hDe (i) : 0 ≤ D i * e i := mul_nonneg (hD i) (h3 u i)
  have hx : x ∈ P := Span.self_mem_window
  have hsx (z) (hz : z ∈ P) : D z * e z ≤ S :=
    Finset.single_le_sum (f := fun z => D z * e z) (fun i _ => hDe i) hz
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hDe i
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hh := height_mem hβ E η x
  let h := height β 0 (amplitude E.p η) x
  -- the first and the last step
  have hend (i) : height β 0 (amplitude E.p η) i ^ 2 * (u i - q i) ^ 2 ≤ C * (D i * e i) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)).trans
      ((h1 u i 0).trans_eq (mul_assoc _ _ _))
  have a1 : (h * (u x - q x)) ^ 2 ≤ C * S := by
    rw [mul_pow]
    exact (hend x).trans (mul_le_mul_of_nonneg_left (hsx x hx) hC)
  have a3 : (u y - q y) ^ 2 ≤ t⁻¹ ^ 2 * (C * S) := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hty 2) (sq_nonneg _)).trans ?_
    exact (hend y).trans (mul_le_mul_of_nonneg_left (hsx y hy) hC)
  -- the steps between
  have a2 : (q y - q x) ^ 2 ≤ 18 * b * (C * S) := by
    refine (box_jump hy q).trans ?_
    have h4 : ∑ f ∈ bondsIn P, (q (target f) - q f.1) ^ 2 ≤ 3 * (C * S) := by
      have h5 (f : LatticeBond) : (q (target f) - q f.1) ^ 2 ≤ C * (D f.1 * e f.1) :=
        (h2 u f.1 (target f, 0) (near_self f).1 (f.1, 0) (near_self f).2).trans_eq (mul_assoc _ _ _)
      refine (Finset.sum_le_sum fun f _ => h5 f).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun f _ _ => mul_nonneg hC (hDe f.1)).trans_eq ?_
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      norm_num
      exact .inl rfl
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)
  have hsq (r : ℝ) : (h * r) ^ 2 ≤ r ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hh.1 hh.2)
  have a4 : (h * (u x - u y)) ^ 2 ≤
      3 * ((h * (u x - q x)) ^ 2 + (h * (q y - q x)) ^ 2 + (h * (u y - q y)) ^ 2) := by
    have e1 : h * (u x - u y) = h * (u x - q x) - h * (q y - q x) - h * (u y - q y) := by ring
    rw [e1]
    nlinarith [sq_nonneg (h * (u x - q x) + h * (q y - q x)), sq_nonneg (h * (u x - q x) + h * (u y - q y)),
      sq_nonneg (h * (q y - q x) - h * (u y - q y))]
  have a5 := hsq (q y - q x)
  have a6 := hsq (u y - q y)
  have a7 : 0 ≤ C * S := mul_nonneg hC hS
  change (h * (u x - u y)) ^ 2 ≤ 3 * C * (2 + t⁻¹ ^ 2 + 18 * b) * S
  have a8 : 3 * C * (2 + t⁻¹ ^ 2 + 18 * b) * S =
      3 * (2 * (C * S) + t⁻¹ ^ 2 * (C * S) + 18 * b * (C * S)) := by ring
  rw [a8]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
