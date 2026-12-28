module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Scale

/-!
# One common observation radius for the inner sources

The outer magnetic points have a fixed radius independent of the shell
scale. Two reflected copies of the inner cluster can use the same
shrinking radius as one copy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open Sphere (planeMirror)

variable {k m n : ℕ} {ρ δ : ℝ} {u : Config 2 k} {y : Config 2 m}

theorem Apart.append {x : Config 2 n} {r : Fin n → ℝ} {s : Fin m → ℝ}
    (hx : Apart x r) (hy : Apart y s)
    (h : ∀ i j, 10 * (r i + s j) < dist (x i) (y j)) :
    Apart (Fin.append x y) (Fin.append r s) := by
  intro i j hij
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact hx (fun he => hij (congrArg (Fin.castAdd m) he))
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      exact h i j
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Fin.append_right]
      rw [dist_comm,add_comm]
      exact h j i
    | right j =>
      simp only [Fin.append_right]
      exact hy (fun he => hij (congrArg (Fin.natAdd n) he))

/-- A single number works for every outer point and every inner order. -/
structure Clear (δ : ℝ) (y : Config 2 m) : Prop where
  pos : 0 < δ
  small : δ < 1
  apart : Apart y (fun _ => δ)
  away : ∀ j, 40 * δ < ‖y j‖

theorem exists_clear (hy : Function.Injective (withCenter y)) : ∃ δ, Clear δ y := by
  have ht : Tendsto (fun d : ℝ => 40*d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id] using
      ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul 40
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : Fin (m+1), ∀ _ : i ≠ j,
      40*δ < dist (withCenter y i) (withCenter y j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij =>
      ht.eventually_lt_const (dist_pos.mpr (hy.ne hij))
  obtain ⟨δ,hδ,h1,h⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
      (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and hh)).exists
  change 0 < δ at hδ
  refine ⟨δ,hδ,h1,?_,?_⟩
  · intro i j hij
    have hx := h i.succ j.succ (fun he => hij (Fin.succ_injective _ he))
    simp only [withCenter, Fin.cons_succ] at hx
    linarith only [hδ,hx]
  · intro i
    simpa only [withCenter, Fin.cons_zero, Fin.cons_succ, dist_zero_right] using
      h i.succ 0 (Fin.succ_ne_zero _)

def placed (ρ : ℝ) (u : Config 2 k) (y : Config 2 m) : Config 2 (k+1+m) :=
  Fin.append (inner ρ u) y

def radii (k m : ℕ) (ρ δ : ℝ) : Fin (k+1+m) → ℝ :=
  Fin.append (fun _ : Fin (k+1) => width k ρ) (fun _ : Fin m => δ)

theorem radii_pos (k m : ℕ) (hρ : 0 < ρ) (hδ : 0 < δ) (i : Fin (k+1+m)) :
    0 < radii k m ρ δ i := by
  cases i using Fin.addCases with
  | left i => simpa only [radii, Fin.append_left] using width_pos k hρ
  | right i => simpa only [radii, Fin.append_right] using hδ

theorem placed_apart (hy : Clear δ y) (hρ : 0 < ρ) (hr : ρ < δ) (hu : u ∈ shell k) :
    Apart (placed ρ u y) (radii k m ρ δ) := by
  apply (inner_apart hρ hu).append hy.apart
  intro i j
  have hv : ‖y j‖ ≤ dist (inner ρ u i) (y j) + ‖inner ρ u i‖ := by
    rw [dist_comm,dist_eq_norm]
    exact norm_le_norm_sub_add _ _
  linarith only [hρ,hr,hy.away j,hv,inner_le hρ hu i,width_small k hρ]

theorem mirror_apply (ρ : ℝ) (x : Point 2) (i : Fin 3) :
    planeMirror ρ x i = if i = 0 then ρ - x 0 else x i := by
  change ((Stress.reflection axisTime).mulVec x + ρ • axisTime) i = _
  rw [Geometry.reflection_apply,radius_axisTime]
  by_cases hi : i = 0
  · subst i
    simp [axisTime,axis,Pi.single_apply,dotProduct]
    ring
  · simp [axisTime,axis,hi]

theorem mirror_dist (ρ : ℝ) (x z : Point 2) :
    dist (planeMirror ρ x) (planeMirror ρ z) = dist x z := by
  have hh (i : Fin 3) :
      ‖planeMirror ρ x i - planeMirror ρ z i‖ = ‖x i - z i‖ := by
    rw [mirror_apply, mirror_apply]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl,ite_eq_left rfl,sub_sub_sub_cancel_left,norm_sub_rev]
    · simp [hi]
  simp only [dist_eq_norm]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Pi.sub_apply,hh]
    exact norm_le_pi_norm (x-z) i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Pi.sub_apply,← hh]
    exact norm_le_pi_norm (planeMirror ρ x - planeMirror ρ z) i

def doubled (ρ : ℝ) (u : Config 2 k) : Config 2 (k+1+(k+1)) :=
  Fin.append (inner ρ u) (planeMirror ρ ∘ inner ρ u)

theorem doubled_apart (hρ : 0 < ρ) (hu : u ∈ shell k) :
    Apart (doubled ρ u)
      (Fin.append (fun _ : Fin (k+1) => width k ρ) (fun _ : Fin (k+1) => width k ρ)) := by
  apply (inner_apart hρ hu).append
  · intro i j hij
    simp only [Function.comp_apply,mirror_dist]
    exact inner_apart hρ hu hij
  · intro i j
    have hh (a : Fin (k+1)) : inner ρ u a 0 ≤ ρ/32 :=
      (le_abs_self _).trans ((norm_le_pi_norm (inner ρ u a) 0).trans (inner_le hρ hu a))
    rw [Function.comp_apply,dist_eq_norm]
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ 0)
    rw [Pi.sub_apply,mirror_apply,ite_eq_left rfl,Real.norm_eq_abs]
    exact lt_of_lt_of_le (by linarith only [hρ,width_small k hρ,hh i,hh j]) (neg_le_abs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
