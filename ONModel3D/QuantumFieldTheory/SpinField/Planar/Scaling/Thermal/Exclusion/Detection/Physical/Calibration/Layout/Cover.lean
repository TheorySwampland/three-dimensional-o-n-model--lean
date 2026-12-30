module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite cover of the inner annulus is shared by every outer
truncation. Extra centers contribute only beyond the inner boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout

open Set Metric
open Equator.Loop.Time.Lower.Frame (Halo)
open Equator.Loop.Time.Lower.Contact (openSquare openSquare_open squareUnion squareUnion_open squareUnion_window)
open Planar.Recovery.Plane.Contact (closure_squareUnion_subset squareUnion_mono)
open scoped Classical

variable {a t : ℝ} (ha : 0 < a)

include ha in
theorem centers {K : Set ℂ} (hc : IsCompact K) :
    ∃ F : Finset ℂ, (∀ x ∈ F, x ∈ K) ∧ K ⊆ squareUnion F (a/32) := by
  obtain ⟨s,hs,hf,hu⟩ := hc.finite_cover_balls (show 0 < a/32 by positivity)
  refine ⟨hf.toFinset,fun x hx => hs ((hf.mem_toFinset).mp hx),fun y hy => ?_⟩
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (hu hy)
  rw [mem_ball,dist_eq_norm] at hyx
  exact mem_iUnion₂.mpr ⟨x,hf.mem_toFinset.mpr hx,
    (Complex.abs_re_le_norm (y-x)).trans_lt hyx,(Complex.abs_im_le_norm (y-x)).trans_lt hyx⟩

def safe (a : ℝ) (F : Finset ℂ) : Prop := ∀ z ∈ F, z ∉ openSquare 0 (15*a/8)

structure Cover (a : ℝ) (F : Finset ℂ) : Prop where
  near : safe a F
  full : closedBall 0 (8*a) \ openSquare 0 (15*a/8) ⊆ squareUnion F (a/32)
  inhabited : F.Nonempty

include ha in
theorem exists_cover : ∃ F, Cover a F := by
  have hc : IsCompact (closedBall (0:ℂ) (8*a) \ openSquare 0 (15*a/8)) :=
    (isCompact_closedBall _ _).inter_right (openSquare_open _ _).isClosed_compl
  obtain ⟨F,hs,hf⟩ := centers ha hc
  refine ⟨F,fun z hz => (hs z hz).2,hf,?_⟩
  have hm : ((4*a : ℝ) : ℂ) ∈ closedBall 0 (8*a) \ openSquare 0 (15*a/8) := by
    rw [mem_sdiff,mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    refine ⟨by linarith,fun hh => ?_⟩
    have h := (axis.mp hh).1
    rw [Complex.ofReal_re,abs_of_pos (by positivity)] at h
    linarith
  obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hf hm)
  exact ⟨z,hz⟩

structure Extension (a : ℝ) (m : ℕ) (F : Finset ℂ) : Prop where
  far : ∀ z ∈ F, z ∉ openSquare 0 (2*a)
  full : closedBall 0 (m:ℝ) \ openSquare 0 (2*a) ⊆ squareUnion F (a/32)

include ha in
theorem exists_extension (m : ℕ) : ∃ F, Extension a m F := by
  have hc : IsCompact (closedBall (0:ℂ) (m:ℝ) \ openSquare 0 (2*a)) :=
    (isCompact_closedBall _ _).inter_right (openSquare_open _ _).isClosed_compl
  obtain ⟨F,hs,hf⟩ := centers ha hc
  exact ⟨F,fun z hz => (hs z hz).2,hf⟩

variable {F J : Finset ℂ} {m : ℕ}

theorem border_contains (ht : t ∈ Ioo (0:ℝ) 1) (F : Finset ℂ) :
    squareUnion F (a/32) ⊆ (border ha F).hole t :=
  subset_closure.trans ((border ha F).bounds ht).1

include ha in
theorem union_safe (hF : Cover a F) (hJ : Extension a m J) : safe a (F ∪ J) := by
  intro x hx h
  exact (Finset.mem_union.mp hx).elim (fun hf => hF.near x hf h)
    (fun hj => hJ.far x hj (axis_le (by linarith) h))

theorem border_present (ht : t ∈ Ioo (0:ℝ) 1) (hf : F.Nonempty) :
    ((border ha F).hole t).Nonempty := by
  obtain ⟨x,hx⟩ := hf
  refine ⟨x,border_contains ha ht F (mem_iUnion₂.mpr ⟨x,hx,?_⟩)⟩
  change |x.re-x.re| < a/32 ∧ |x.im-x.im| < a/32
  simp only [sub_self,abs_zero,and_self]
  positivity

theorem outer_apart (ht : t ∈ Ioo (0:ℝ) 1) (hf : safe a F) :
    Disjoint (closure ((innerHalo ha).outer t)) (closure ((border ha F).outer t)) :=
  (border_away ha hf ht (c := 2*(7*a/8)) (by linarith)).mono_left (inner_margin ha ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout
end
