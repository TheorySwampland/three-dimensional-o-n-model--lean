module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Three
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip
import Mathlib.Tactic.Linarith

/-! The three products of buffered pieces use a horizontal or vertical
strip test. Each buffered patch retreats from its own boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange

open Critical Filter Finset MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (nested nested_le StripTest)
open Hole.Rectangle (Side hole collar lower upper coord mem_buffer hole_union_collar)
open Hole.Rectangle.Side
open Hole.Layer (patch holes mem_patch_iff localOp joint localOp_on joint_on)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
  {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
  {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)

private theorem band_test {r : ℕ → ℝ} (hr : ∀ i, r i = Real.exp (t i)) {u v : ℂ}
    (hord : ∀ d, coord u d ≤ coord v d) {δ M w : ℝ} (hδ : 0 < δ) (hw : 0 < w)
    (h : StripTest hν hW (ht.mono_left hu)) (j : Side) (D : Finset Side)
    (d : Fin 2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (he : ∀ k ∈ D,
      (σ = 1 ∧ coord (upper u v δ M j) d ≤ coord (lower u v δ M k) d) ∨
      (σ = -1 ∧ coord (upper u v δ M k) d ≤ coord (lower u v δ M j) d)) :
    Sheet.Test hν hu (nested_le U hW) ht (hole r u v δ M w) (collar r u v δ M w) j D := by
  let Y := hole r u v δ M w
  let Z := collar r u v δ M w
  have hpos (i : ℕ) : 0 < r i := by rw [hr]; exact Real.exp_pos _
  have hsep : ∀ᶠ i in U, Hole.Layer.separated Y Z i := .of_forall fun i =>
    Hole.Rectangle.separated (hpos i) hord hδ hw
  have hf := Hole.Rectangle.framed (u := u) (v := v) (δ := δ) (M := M) (nested U W) hr hw.le
  have hs : 0 < 4*w/3 := by linarith only [hw]
  refine h (hf j) (Hole.Layer.framed Y Z hf D) (j := d) hσ hs ?_
    (localOp Y Z j) (joint Y Z D) (localOp_on Y Z (nested_le U hW) hsep j)
      (joint_on Y Z (nested_le U hW) hsep D)
  refine .of_forall fun p x hx y hy => ?_
  obtain ⟨k,hk,hy⟩ := (mem_patch_iff Y Z D).mp hy
  have hp := hpos p.1
  change x ∈ patch (hole r u v δ M w j) (collar r u v δ M w j) p.1 p.2.1 at hx
  change y ∈ patch (hole r u v δ M w k) (collar r u v δ M w k) p.1 p.2.1 at hy
  simp only [patch,hole_union_collar hp hw.le] at hx hy
  obtain ⟨hxl,hxu⟩ := (mem_buffer hp).mp hx d
  obtain ⟨hyl,hyu⟩ := (mem_buffer hp).mp hy d
  have hgap : 4*w/3 ≤ σ*((y d:ℝ)/r p.1 - (x d:ℝ)/r p.1) := by
    rcases he k hk with ⟨rfl,hord'⟩ | ⟨rfl,hord'⟩
    · rw [one_mul]
      linarith only [hxu,hyl,hord']
    · rw [neg_one_mul]
      linarith only [hxl,hyu,hord']
  have hg := mul_le_mul_of_nonneg_right hgap hp.le
  rwa [← sub_div,mul_assoc,div_mul_cancel₀ _ hp.ne',hr p.1] at hg

theorem three_of_strip {a : ℕ → Spacing} (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (h : StripTest hν hW (ht.mono_left hu)) : Three hν hu hW ht a := by
  intro u v ho δ M w hδ hw
  have hr (i : ℕ) : ((a i).val)⁻¹ = Real.exp (t i) := (congrArg Inv.inv (he i)).trans (inv_inv _)
  have h₀ : u.re ≤ v.re := ho 0
  have h₁ : u.im ≤ v.im := ho 1
  refine ⟨band_test hν hu hW ht hr ho hδ hw h top {bottom,left,right} 1 (Or.inr rfl) ?_,
    band_test hν hu hW ht hr ho hδ hw h bottom {left,right} 1 (Or.inl rfl) ?_,
    band_test hν hu hW ht hr ho hδ hw h left {right} 0 (Or.inl rfl) ?_⟩
  · intro k hk
    refine Or.inr ⟨rfl,?_⟩
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · change u.im-δ ≤ v.im+δ
      linarith only [h₁,hδ]
    · exact le_rfl
    · exact le_rfl
  · intro k hk
    refine Or.inl ⟨rfl,?_⟩
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact le_rfl
  · intro k hk
    obtain rfl := mem_singleton.mp hk
    refine Or.inl ⟨rfl,?_⟩
    change u.re-δ ≤ v.re+δ
    linarith only [h₀,hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
