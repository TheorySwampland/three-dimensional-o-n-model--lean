module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Exterior
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Each unshrunk piece is separated from the buffered parts of all
other pieces by the full retreat of the latter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange

open Filter Finset MeasureTheory UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Hole.Rectangle (Side lower upper coord hole buffer collar mem_buffer hole_union_collar)
open Hole.Layer (Region patch holes localOp joint mem_patch_iff localOp_on joint_on)
open Light.Plane (samplePoint rectangle mem_rectangle)
open scoped Topology

variable {r t : ℕ → ℝ} {u v : ℂ} {δ M w : ℝ}

private theorem ordered (hord : ∀ i, coord u i ≤ coord v i) (hδ : 0 ≤ δ)
    {j k : Side} (hjk : j ≠ k) :
    ∃ d : Fin 2, coord (upper u v δ M j) d ≤ coord (lower u v δ M k) d ∨
      coord (upper u v δ M k) d ≤ coord (lower u v δ M j) d := by
  have hre : u.re ≤ v.re := hord 0
  have him : u.im ≤ v.im := hord 1
  cases j <;> cases k <;> try contradiction
  all_goals
    first
    | refine ⟨1,Or.inl ?_⟩
      dsimp [upper,lower,coord]
      linarith only [him,hδ]
    | refine ⟨1,Or.inr ?_⟩
      dsimp [upper,lower,coord]
      linarith only [him,hδ]
    | refine ⟨0,Or.inl ?_⟩
      dsimp [upper,lower,coord]
      linarith only [hre,hδ]
    | refine ⟨0,Or.inr ?_⟩
      dsimp [upper,lower,coord]
      linarith only [hre,hδ]

private theorem coord_sample (hr : ∀ i, r i = Real.exp (t i)) (i : ℕ) (x : Sweep.Site) (d : Fin 2) :
    coord (samplePoint t i x) d = (x d : ℝ)/r i := by
  fin_cases d
  · change (Real.exp (-t i) • Sweep.embed x).re = (x 0 : ℝ)/r i
    simp only [Complex.smul_re,Sweep.embed_re,smul_eq_mul,hr,Real.exp_neg,div_eq_mul_inv]
    exact mul_comm _ _
  · change (Real.exp (-t i) • Sweep.embed x).im = (x 1 : ℝ)/r i
    simp only [Complex.smul_im,Sweep.embed_im,smul_eq_mul,hr,Real.exp_neg,div_eq_mul_inv]
    exact mul_comm _ _

private theorem rect_coord {a b z : ℂ} :
    z ∈ rectangle a b ↔ ∀ d, coord a d ≤ coord z d ∧ coord z d ≤ coord b d := by
  rw [mem_rectangle]
  constructor
  · intro h d
    fin_cases d
    · exact ⟨h.1.1,h.2.1⟩
    · exact ⟨h.1.2,h.2.2⟩
  · intro h
    exact ⟨⟨(h 0).1,(h 1).1⟩,⟨(h 0).2,(h 1).2⟩⟩

private theorem coord_distance (x z : ℂ) (d : Fin 2) : |coord x d-coord z d| ≤ dist x z := by
  rw [dist_eq_norm]
  fin_cases d
  · change |x.re-z.re| ≤ ‖x-z‖
    exact Complex.abs_re_le_norm (x-z)
  · change |x.im-z.im| ≤ ‖x-z‖
    exact Complex.abs_im_le_norm (x-z)

private theorem patch_in_rectangle (hr : ∀ i, r i = Real.exp (t i)) (hw : 0 ≤ w)
    (j : Side) {i n : ℕ} {x : Sweep.Site}
    (hx : x ∈ patch (hole r u v δ M w j) (collar r u v δ M w j) i n) :
    samplePoint t i x ∈ rectangle (lower u v δ M j) (upper u v δ M j) := by
  have hp : 0 < r i := by rw [hr]; exact Real.exp_pos _
  simp only [patch,hole_union_collar hp hw] at hx
  refine rect_coord.mpr fun d => ?_
  obtain ⟨h₁,h₂⟩ := (mem_buffer hp).mp hx d
  rw [coord_sample hr]
  constructor <;> linarith only [h₁,h₂,hw]

private theorem patch_outside_rectangle (hr : ∀ i, r i = Real.exp (t i)) (hord : ∀ d, coord u d ≤ coord v d)
    (hδ : 0 ≤ δ) (hw : 0 ≤ w) {j k : Side} (hjk : j ≠ k) {i n : ℕ} {y : Sweep.Site} {z : ℂ}
    (hy : y ∈ patch (hole r u v δ M w k) (collar r u v δ M w k) i n)
    (hz : z ∈ rectangle (lower u v δ M j) (upper u v δ M j)) : 2*w/3 ≤ dist (samplePoint t i y) z := by
  have hp : 0 < r i := by rw [hr]; exact Real.exp_pos _
  simp only [patch,hole_union_collar hp hw] at hy
  obtain ⟨d,hjk | hkj⟩ := ordered (M := M) hord hδ hjk
  · obtain ⟨hy',_⟩ := (mem_buffer hp).mp hy d
    have hz' := (rect_coord.mp hz d).2
    have hgap : 2*w/3 ≤ coord (samplePoint t i y) d - coord z d := by
      rw [coord_sample hr]
      linarith only [hy',hz',hjk]
    exact (hgap.trans (le_abs_self _)).trans (coord_distance _ _ _)
  · obtain ⟨_,hy'⟩ := (mem_buffer hp).mp hy d
    have hz' := (rect_coord.mp hz d).1
    have hgap : 2*w/3 ≤ -(coord (samplePoint t i y) d - coord z d) := by
      rw [coord_sample hr]
      linarith only [hy',hz',hkj]
    exact (hgap.trans (neg_le_abs _)).trans (coord_distance _ _ _)

theorem test {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (hr : ∀ i, r i = Real.exp (t i)) (hord : ∀ i, coord u i ≤ coord v i)
    (hδ : 0 < δ) (hw : 0 < w) {j : Side} {D : Finset Side} (hj : j ∉ D)
    (h : Lower.Surface.ExteriorTest hν hv (ht.mono_left hu)) :
    Sheet.Test hν hu hv ht (hole r u v δ M w) (collar r u v δ M w) j D := by
  let Y := hole r u v δ M w
  let Z := collar r u v δ M w
  have hsep : ∀ᶠ i in U, Hole.Layer.separated Y Z i := .of_forall fun i =>
    Hole.Rectangle.separated (show 0 < r i by rw [hr]; exact Real.exp_pos _) hord hδ hw
  have hpos : 0 < 2*w/3 := by linarith only [hw]
  refine h (a := lower u v δ M j) (b := upper u v δ M j) hpos
    (Q := patch (Y j) (Z j)) (P := patch (holes Y D) (holes Z D)) ?_ ?_
    (localOp Y Z j) (joint Y Z D) (localOp_on Y Z hv hsep j) (joint_on Y Z hv hsep D)
  · exact .of_forall fun _ _ hx => patch_in_rectangle hr hw.le j hx
  · refine .of_forall fun p y hy z hz => ?_
    obtain ⟨k,hk,hy'⟩ := (mem_patch_iff Y Z D).mp hy
    have hjk : j ≠ k := fun he => hj (by rw [he]; exact hk)
    exact patch_outside_rectangle hr hord hδ.le hw.le hjk hy' hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
