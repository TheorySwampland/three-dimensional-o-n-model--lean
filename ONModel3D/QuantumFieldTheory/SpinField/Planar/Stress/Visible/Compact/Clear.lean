module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Finite

/-!
# Separation for all finite endpoint expansions

A pair of endpoints stays in the ball of twice the positive
coordinate half-width. The balls exclude the origin, the magnetic
spectators and one another.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {k m : ℕ} {Δ B : ℝ} {ξ : Fin k → Tensor} {δ : Fin k → ℝ}
    {X : Config 2 k} {Y : Config 2 m}

theorem injective_withCenter_cons {x : Point 2} :
    Function.Injective (withCenter (Fin.cons x Y)) ↔
      x ≠ 0 ∧ (∀ j, x ≠ Y j) ∧ Function.Injective (withCenter Y) := by
  simp only [withCenter, Fin.cons_injective_iff, Set.mem_range, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]
  grind

private theorem shifted_clear {x v : Point 2} {d : ℝ}
    (hy : Function.Injective (withCenter Y)) (hv : v ≠ 0) (hd : ‖v‖ ≤ d)
    (h0 : d < ‖x‖) (hxy : ∀ j, d < dist x (Y j)) :
    Function.Injective (withCenter (Fin.cons (x + v) (Fin.cons (x - v) Y))) := by
  have ha : dist x (x+v) ≤ d := by simpa only [dist_self_add_right] using hd
  have hb : dist x (x-v) ≤ d := by simpa only [dist_self_sub_right] using hd
  rw [injective_withCenter_cons, injective_withCenter_cons]
  rw [← dist_zero_right x] at h0
  refine ⟨fun e => h0.not_ge (e ▸ ha), ?_, fun e => h0.not_ge (e ▸ hb),
    fun j e => (hxy j).not_ge (e ▸ hb), hy⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, sub_eq_add_neg]
    exact fun e => hv (neg_eq_self.mp (add_left_cancel e.symm))
  | succ j =>
    rw [Fin.cons_succ]
    exact fun e => (hxy j).not_ge (e ▸ ha)

private theorem farther {x y z : Point 2} {r s : ℝ}
    (h : 2 * (r + s) < dist x y) (hh : dist y z ≤ 2 * s) : 2 * r < dist x z := by
  linarith only [h, hh, dist_triangle_right x y z]

theorem clear_of_gap (hy : Function.Injective (withCenter Y)) (hp : ∀ i, 0 < δ i)
    (h0 : ∀ i, 2 * δ i < ‖X i‖) (hxy : ∀ i j, 2 * δ i < dist (X i) (Y j))
    (hxx : Pairwise fun i j => 2 * (δ i + δ j) < dist (X i) (X j)) :
    Clear X δ Y := by
  induction k generalizing m with
  | zero => exact hy
  | succ k ih =>
    rw [Clear]
    intro i
    let v := (Real.sqrt 2 * δ 0) • dir i
    have hv : v ≠ 0 := smul_ne_zero (mul_ne_zero (by positivity) (hp 0).ne')
      (Insertion.Radial.dir_ne i)
    have hd : ‖v‖ ≤ 2 * δ 0 := by
      refine (Collision.norm_le_radius v).trans ?_
      have h := hp 0
      unfold v
      rw [Geometry.interaction_radius, Insertion.Radial.radius_face (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) h.le
    have hy' : Function.Injective (withCenter (points (δ 0) (X 0, Y) i)) :=
      shifted_clear hy hv hd (h0 0) (hxy 0)
    refine ih (X := Fin.tail X) (δ := Fin.tail δ) hy' (fun j => hp j.succ)
      (fun j => h0 j.succ) ?_ ?_
    · intro j u
      have h := hxx (Fin.succ_ne_zero j)
      cases u using Fin.cases with
      | zero =>
        simp only [points, Fin.cons_zero]
        exact farther h (by simpa only [dist_self_add_right] using hd)
      | succ u =>
        cases u using Fin.cases with
        | zero =>
          simp only [points, Fin.cons_succ, Fin.cons_zero]
          exact farther h (by simpa only [dist_self_sub_right] using hd)
        | succ u =>
          simp only [points, Fin.cons_succ]
          exact hxy j.succ u
    exact fun _ _ h => hxx (Fin.succ_injective _ |>.ne h)

theorem eventually_clear_one {x : Point 2}
    (hy : Function.Injective (withCenter (Fin.cons x Y))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Clear ![x] ![t] Y := by
  obtain ⟨hx, hxy, hY⟩ := injective_withCenter_cons.mp hy
  have ht : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id] using
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul 2
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 2 * t < dist x (Y i) :=
    eventually_all.mpr fun i => ht.eventually_lt_const (dist_pos.mpr (hxy i))
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (norm_pos_iff.mpr hx), hb]
    with t hp h0 hxy'
  refine clear_of_gap hY (fun i => ?_) (fun i => ?_) (fun i j => ?_) ?_
  · fin_cases i
    exact hp
  · fin_cases i
    exact h0
  · fin_cases i
    exact hxy' j
  exact fun i j hij => (hij (Subsingleton.elim i j)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
