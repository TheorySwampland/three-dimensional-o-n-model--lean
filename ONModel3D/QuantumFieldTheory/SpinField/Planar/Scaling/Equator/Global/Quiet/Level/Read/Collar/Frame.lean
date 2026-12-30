module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Collar.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Level
import Mathlib.Tactic.Linarith

/-! The two measured strips are chosen by growing the weighted
balls around the observed sites. Every point outside the last
family of balls is available for the remote endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar

open Finset StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (Cut)
open Success (Gate)
open scoped Classical

variable {n : ℕ} {Z P Q : Finset Sweep.Site} {a : Site → ℝ} {r s : ℝ}

def band (n : ℕ) (Z P : Finset Sweep.Site) (a : Site → ℝ) (r : ℝ) :=
  (layer n \ Z).filter fun x => close P a r (place x)

theorem band_mono (h : Wide P a) (hrs : r ≤ s) :
    band n Z P a r ⊆ band n Z P a s := fun _ hi =>
  mem_filter.mpr ⟨(mem_filter.mp hi).1,close_mono h hrs (mem_filter.mp hi).2⟩

theorem band_left : Disjoint Z (band n Z P a r) :=
  disjoint_sdiff_self_right.mono_right (filter_subset ..)

theorem band_right {i : Sweep.Site} (hi : i ∈ (layer n \ Z) \ band n Z P a r) :
    ¬ close P a r (place i) :=
  fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)

theorem cut_section {A V : Finset Sweep.Site} (hp : P.Nonempty)
    (hz : Z ⊆ layer n) (hv : V ⊆ layer n \ Z) (ha : A ⊆ V)
    (h : Band P A ((layer n \ Z) \ V) a r) :
    Cut n (Z ∪ (V \ A)) A ((layer n \ Z) \ V) (shell hp a n r) := by
  have hvz := (subset_sdiff.mp hv).2.symm
  have hE : Z ∪ (V \ A) ∪ A = Z ∪ V := by rw [union_assoc,sdiff_union_of_subset ha]
  refine h.cut hp (disjoint_union_left.mpr ⟨hvz.mono_right ha,disjoint_sdiff_self_left⟩)
    (disjoint_union_left.mpr ⟨disjoint_sdiff_self_right.mono_right sdiff_subset,
      disjoint_sdiff_self_right.mono_left sdiff_subset⟩)
    (disjoint_sdiff_self_right.mono_left ha) ?_
  rw [hE,union_assoc,union_sdiff_of_subset hv,union_sdiff_of_subset hz]

structure Frame (n : ℕ) (Z P Q : Finset Sweep.Site) (a : Site → ℝ) : Prop where
  nonempty : P.Nonempty
  base : Z ⊆ layer n
  near : P ⊆ layer n \ Z
  far : Q ⊆ layer n \ Z
  wide : Wide P a
  away : ∀ i ∈ P, ∀ j ∈ Q, 11*a (place i) ≤ dist (place i) (place j)

namespace Frame

variable (h : Frame n Z P Q a)

include h in
theorem first : P ⊆ band n Z P a 4 := by
  intro i hi
  refine mem_filter.mpr ⟨h.near hi,i,hi,?_⟩
  rw [path_zero]
  linarith only [h.wide i hi]

include h in
theorem second : Q ⊆ (layer n \ Z) \ band n Z P a 10 := by
  intro j hj
  refine mem_sdiff.mpr ⟨h.far hj,fun h' => ?_⟩
  obtain ⟨i,hi,he⟩ := (mem_filter.mp h').2
  have hv := path_ge (place j) i
  rw [dist_comm] at hv
  linarith only [hv,h.away i hi j hj,h.wide i hi,he]

include h in
theorem inner : Band P P ((layer n \ Z) \ band n Z P a 4) a 0 := by
  refine ⟨h.wide,fun i hi => ⟨i,hi,by rw [path_zero,zero_mul]⟩,?_⟩
  intro j hj
  rw [zero_add]
  exact band_right hj

include h in
theorem outer : Band P (band n Z P a 6) ((layer n \ Z) \ band n Z P a 10) a 6 := by
  refine ⟨h.wide,fun _ hi => (mem_filter.mp hi).2,?_⟩
  intro j hj
  rw [show (6:ℝ)+4 = 10 by norm_num]
  exact band_right hj

def gate : Gate n Z P Q where
  C := band n Z P a 4 \ P
  D := band n Z P a 10 \ band n Z P a 6
  W := band n Z P a 6
  E := (layer n \ Z) \ band n Z P a 4
  F := (layer n \ Z) \ band n Z P a 10
  T := shell h.nonempty a n 0
  U := shell h.nonempty a n 6
  inner := cut_section h.nonempty h.base (filter_subset ..) h.first h.inner
  outer := cut_section h.nonempty h.base (filter_subset ..)
    (band_mono h.wide (by norm_num : (6:ℝ) ≤ 10)) h.outer
  near := h.first.trans (band_mono h.wide (by norm_num))
  edge := sdiff_subset.trans (band_mono h.wide (by norm_num))
  far := h.second
  left := band_left.mono_right sdiff_subset
  right := band_left.mono_right sdiff_subset

theorem room_eq : Z ∪ h.gate.D ∪ h.gate.W = Z ∪ band n Z P a 10 := by
  rw [union_assoc]
  exact congrArg (Z ∪ ·) (sdiff_union_of_subset (band_mono h.wide (by norm_num : (6:ℝ) ≤ 10)))

theorem cost_gap (hs : Slow a) (x : Site) (hx : x ∈ Equator.Prior.flat h.gate.C)
    (y : Site) (hy : y ∈ Equator.Prior.flat h.gate.D) : a x ≤ 16 * dist x y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  change i ∈ band n Z P a 4 \ P at hi
  change j ∈ band n Z P a 10 \ band n Z P a 6 at hj
  have hi' : close P a 4 (place i) := (mem_filter.mp (mem_sdiff.mp hi).1).2
  refine close_band h.wide hs (by norm_num : (4:ℝ) ≤ 6) hi' ?_
  rw [show (4:ℝ)+2 = 6 by norm_num]
  exact fun e => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hj).1).1,e⟩)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar
end
