module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle
import Mathlib.Tactic.Linarith

/-! Three strip tests suffice to multiply all four buffered
operators of a rectangular frame on the physical sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Finset
open Equator.Loop.Time Equator.Loop.Time.Light
open Light.Plane (nested nested_le Framed)
open Surface.Strip (StripTest Tested tested_pair)
open Surface.Plane (observe observe_inner inject inject_observe realize origin Hilbert clock)
open Recovery.Plane.Hole.Rectangle (Side hole collar lower upper coord mem_buffer hole_union_collar)
open Recovery.Plane.Hole.Rectangle.Side
open Recovery.Plane.Hole.Layer (Region patch holes separated mem_patch_iff)
open scoped InnerProductSpace
open scoped Topology

variable (β : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

local notation "V" => nested U W
local notation "hV" => nested_le U hW
local notation "obs" => observe β hV ht

def Test (Y Z : Side → Region) (j : Side) (D : Finset Side) : Prop :=
  ∃ s : ℝ, 0 < s ∧ Tested β hV ht s (localOp β Y Z j) (joint β Y Z D)

def Three (Y Z : Side → Region) : Prop :=
  Test β hW ht Y Z top {bottom,left,right} ∧
  Test β hW ht Y Z bottom {left,right} ∧ Test β hW ht Y Z left {right}

private theorem band_test {r : ℕ → ℝ} (hr : ∀ i, r i = Real.exp (t i)) {u v : ℂ}
    (hord : ∀ d, coord u d ≤ coord v d) {δ M w : ℝ} (hδ : 0 < δ) (hw : 0 < w)
    (h : StripTest β hW ht) (j : Side) (D : Finset Side)
    (d : Fin 2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (he : ∀ k ∈ D,
      (σ = 1 ∧ coord (upper u v δ M j) d ≤ coord (lower u v δ M k) d) ∨
      (σ = -1 ∧ coord (upper u v δ M k) d ≤ coord (lower u v δ M j) d)) :
    Test β hW ht (hole r u v δ M w) (collar r u v δ M w) j D := by
  let Y := hole r u v δ M w
  let Z := collar r u v δ M w
  have hpos (i : ℕ) : 0 < r i := by rw [hr]; exact Real.exp_pos _
  have hsep : ∀ᶠ i in U, Recovery.Plane.Hole.Layer.separated Y Z i := .of_forall fun i =>
    Recovery.Plane.Hole.Rectangle.separated (hpos i) hord hδ hw
  have hf := Recovery.Plane.Hole.Rectangle.framed (u := u) (v := v) (δ := δ) (M := M) (nested U W) hr hw.le
  have hs : 0 < 4*w/3 := by linarith only [hw]
  refine h (hf j) (Recovery.Plane.Hole.Layer.framed Y Z hf D) (j := d) hσ hs ?_
    (localOp β Y Z j) (joint β Y Z D) (localOp_on β Y Z (nested_le U hW) hsep j)
      (joint_on β Y Z (nested_le U hW) hsep D)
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

theorem three_of_strip {r : ℕ → ℝ} (hr : ∀ i, r i = Real.exp (t i))
    {u v : ℂ} (ho : ∀ d, coord u d ≤ coord v d) {δ M w : ℝ}
    (hδ : 0 < δ) (hw : 0 < w) (h : StripTest β hW ht) :
    Three β hW ht (hole r u v δ M w) (collar r u v δ M w) := by
  have h₀ : u.re ≤ v.re := ho 0
  have h₁ : u.im ≤ v.im := ho 1
  refine ⟨band_test β hW ht hr ho hδ hw h top {bottom,left,right} 1 (Or.inr rfl) ?_,
    band_test β hW ht hr ho hδ hw h bottom {left,right} 1 (Or.inl rfl) ?_,
    band_test β hW ht hr ho hδ hw h left {right} 0 (Or.inl rfl) ?_⟩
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

variable (Y Z : Side → Region)

theorem observed_insert {j : Side} {D : Finset Side} (hj : j ∉ D)
    (hd : ∀ᶠ i in U, separated Y Z i)
    (hf : ∀ k, Framed V t (patch (Y k) (Z k))) (h : Test β hW ht Y Z j D) :
    obs (joint β Y Z (insert j D)) = obs (localOp β Y Z j) * obs (joint β Y Z D) := by
  obtain ⟨s, hs, h⟩ := h
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have he := (tested_pair β hV ht hs (.of_forall (commute β Y Z hj)) h x y).1
  rw [inject_observe β hV ht (Recovery.Plane.Hole.Layer.framed Y Z hf D)
        (joint_on β Y Z hV hd D),
      inject_observe β hV ht (hf j) (localOp_on β Y Z hV hd j),
      LinearIsometry.inner_map_map] at he
  rw [observe_inner, Ultra.operator_mul V (.of_forall (joint_insert β Y Z hj))]
  exact he

theorem pass (hd : ∀ᶠ i in U, separated Y Z i)
    (hf : ∀ k, Framed V t (patch (Y k) (Z k))) (h : Three β hW ht Y Z)
    {L : Hilbert β hV ht →L[ℂ] Hilbert β hV ht} (hc : ∀ j, Commute L (obs (localOp β Y Z j))) :
    Commute L (obs (joint β Y Z univ)) := by
  have hu : (univ : Finset Side) = {top, bottom, left, right} := by
    ext i
    cases i <;> simp
  have hj : joint β Y Z {right} = localOp β Y Z right := by
    apply Subtype.ext
    funext p
    have he := joint_insert β Y Z (notMem_empty right) p
    rw [joint_empty, mul_one] at he
    exact he
  rw [hu, observed_insert β hW ht Y Z (by decide) hd hf h.1,
    observed_insert β hW ht Y Z (by decide) hd hf h.2.1,
    observed_insert β hW ht Y Z (by decide) hd hf h.2.2, hj]
  exact (hc top).mul_right ((hc bottom).mul_right ((hc left).mul_right (hc right)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer
end
