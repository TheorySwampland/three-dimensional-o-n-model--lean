module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Collar.Zone
import Mathlib.Tactic.Linarith

/-! Radii need only be given on the observed sites. The lower
envelope of their distance cones extends them to a slow profile.
It preserves the lower cutoff and enlarges covering radii by a
fixed number of grid steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar

open Finset StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Slit (mesh mesh_next Fits)
open scoped Classical

variable {n d l w : ℕ} {P Z Q : Finset Sweep.Site} {r : Sweep.Site → ℝ}
    {x : Site} {i : Sweep.Site}

def extend (hp : P.Nonempty) (r : Sweep.Site → ℝ) (x : Site) : ℝ :=
  (P.image fun i => r i + dist x (place i)).min' (hp.image _)

theorem nearest (hp : P.Nonempty) (r : Sweep.Site → ℝ) (x : Site) :
    ∃ i ∈ P, extend hp r x = r i + dist x (place i) := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem _
    (hp.image fun i => r i + dist x (place i)))
  exact ⟨i,hi,he.symm⟩

theorem extend_le (hp : P.Nonempty) (r : Sweep.Site → ℝ) (x : Site) (hi : i ∈ P) :
    extend hp r x ≤ r i + dist x (place i) :=
  min'_le _ _ (mem_image_of_mem (fun i => r i + dist x (place i)) hi)

theorem site_le (hp : P.Nonempty) (r : Sweep.Site → ℝ) (hi : i ∈ P) :
    extend hp r (place i) ≤ r i := by
  simpa using extend_le hp r (place i) hi

theorem extend_slow (hp : P.Nonempty) (r : Sweep.Site → ℝ) : Slow (extend hp r) := by
  intro x y
  obtain ⟨i,hi,he⟩ := nearest hp r y
  linarith only [he,dist_triangle x y (place i),extend_le hp r x hi]

theorem reach (hp : P.Nonempty) (hx : close P (extend hp r) 10 x) :
    ∃ i ∈ P, dist x (place i) ≤ 10*r i ∧ extend hp r x ≤ 11*r i := by
  obtain ⟨i,hi,he⟩ := hx
  have h : dist x (place i) ≤ 10*r i :=
    (path_ge x i).trans (he.trans (mul_le_mul_of_nonneg_left (site_le hp r hi) (by norm_num)))
  exact ⟨i,hi,h,by linarith only [h,extend_le hp r x hi]⟩

structure Sizes (n d l w : ℕ) (P : Finset Sweep.Site) (r : Sweep.Site → ℝ) : Prop where
  pos : 0 < w
  lower : ∀ i ∈ P, 128*(w:ℝ) ≤ r i
  upper : ∀ i ∈ P, 11*r i < 128*(mesh w l:ℝ)
  room : ∀ i ∈ P, ∀ y, dist y (place i) ≤ 21*r i → y ∈ box n
  cover : ∀ j < l, Fits d (mesh w j)
    (flat (P.filter fun i => r i < 128*(mesh w (j+1):ℝ)))

namespace Sizes

variable (h : Sizes n d l w P r) (hp : P.Nonempty)
include h

theorem low (x : Site) : 128*(w:ℝ) ≤ extend hp r x := by
  obtain ⟨i,hi,he⟩ := nearest hp r x
  rw [he]
  exact (h.lower i hi).trans (le_add_of_nonneg_right dist_nonneg)

theorem wide : Wide P (extend hp r) := by
  intro i _
  have hw : 1 ≤ (w:ℝ) := by exact_mod_cast h.pos
  linarith only [h.low hp (place i),hw]

theorem zone : Zone n (d+256) l w P (extend hp r) := by
  refine ⟨extend_slow hp r,h.pos,fun x _ => h.low hp x,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,_,he⟩ := reach hp (mem_filter.mp hx).2
    exact he.trans_lt (h.upper i hi)
  · intro x hx y hy
    obtain ⟨i,hi,hd,he⟩ := reach hp (mem_filter.mp hx).2
    exact h.room i hi y (by linarith only [dist_triangle y x (place i),hy,hd,he])
  intro j hj
  obtain ⟨F,hF,hf⟩ := h.cover j hj
  refine ⟨F,hF.trans (Nat.le_add_right _ _),fun x hx => ?_⟩
  obtain ⟨_,he⟩ := mem_filter.mp hx
  obtain ⟨i,hi,he'⟩ := nearest hp r x
  have hi' : r i < 128*(mesh w (j+1):ℝ) := by
    linarith only [he,he',dist_nonneg (x := x) (y := place i)]
  obtain ⟨z,hz,hz'⟩ := hf _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hi'⟩))
  refine ⟨z,hz,?_⟩
  rw [mesh_next] at he
  push_cast at he ⊢
  linarith only [he,he',h.lower i hi,hz',dist_triangle x (place i) z,
    Nat.cast_nonneg (α := ℝ) w]

end Sizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar
end
