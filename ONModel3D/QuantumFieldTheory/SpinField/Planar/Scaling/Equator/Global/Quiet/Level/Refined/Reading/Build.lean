module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Conditions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Atom
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! Construct a common chart for a whole angular table. Auxiliary
balls are clipped by the chart before they are added, so each
entry of the enlarged list is still resolved inside that chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner (Rotations rotateSphere)
open Corner.Shape (reading_fixed)
open scoped Pointwise Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x Ω : H}
    {z : ℝ × ℝ} {T : ℝ}

open Refined.Cell (Caps envelope Dilates Resolves Fine tile code code_mem tile_mem)
open Refined.Transverse (Circles)

def axisCenter (i : Fin 3) : ℂ := if i = 0 then 0 else if i = 1 then 6 else 6*Complex.I

abbrev Line (a : ℝ) := Fin 3 × Fin (⌊12/a⌋₊+1)
abbrev Labels (n : ℕ) (a : ℝ) (K : Finset ℂ) := Name n ⊕ K ⊕ Line a

def lineDisk (a : ℝ) (l : Line a) : Set ℂ :=
  ball (axisCenter l.1) (((l.2.val:ℝ)+1)*a)

def overlay (n : ℕ) (κ a : ℝ) (K : Finset ℂ) : Labels n a K → Set ℂ :=
  Sum.elim (catalog κ) (Sum.elim (fun z => envelope κ ∩ ball z.val (a/64))
    fun l => envelope κ ∩ lineDisk a l)

def Covers (κ a : ℝ) (K : Finset ℂ) : Prop :=
  envelope κ ⊆ ⋃ z ∈ K, ball z (a/64)

theorem covers (κ : ℝ) (ha : 0 < a) : ∃ K : Finset ℂ, Covers κ a K := by
  classical
  have hb : Bornology.IsBounded (envelope κ) := isBounded_ball
  obtain ⟨K,_,hk,ht⟩ := exists_finite_cover_balls_of_isCompact_closure hb.isCompact_closure
    (show 0 < a/64 by linarith only [ha])
  refine ⟨hk.toFinset,?_⟩
  simpa only [Covers,Set.Finite.mem_toFinset] using ht

theorem overlay_open (n : ℕ) (hκ : κ ∈ Ioo (1:ℝ) 2) (a : ℝ) (K : Finset ℂ) :
    ∀ i, IsOpen (overlay n κ a K i) := by
  rintro (i|z|l)
  · exact catalog_open hκ i
  · exact isOpen_ball.inter isOpen_ball
  exact isOpen_ball.inter isOpen_ball

theorem overlay_circles (n : ℕ) (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a) (K : Finset ℂ) :
    ∀ i, Circles (frontier (overlay n κ a K i)) := by
  rintro (i|z|l)
  · exact catalog_circles hκ i
  · exact (Circles.ball 0 (Cell.chart_pos hκ)).frontier_inter
      (Circles.ball z.val (by linarith only [ha] : 0 < a/64))
  have hp : 0 < ((l.2.val:ℝ)+1)*a := mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) ha
  exact (Circles.ball 0 (Cell.chart_pos hκ)).frontier_inter (Circles.ball (axisCenter l.1) hp)

theorem chart (w : Seamless M) (n : ℕ) (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    (K : Finset ℂ) : Cell.Chart M (envelope κ) (overlay n κ a K) := by
  refine ⟨w,isOpen_ball,isBounded_ball,overlay_open n hκ a K,?_,
    fun i => (overlay_circles n hκ ha K i).seam w isClosed_frontier⟩
  rintro (i|z|l)
  · exact catalog_inside hκ i
  · exact inter_subset_left
  exact inter_subset_left

theorem display (w : Seamless M) (n : ℕ) (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    (K : Finset ℂ) : Displays κ n (overlay n κ a K) :=
  fun i => (chart w n hκ ha K).resolves (.inl i)

theorem Covers.fine {K : Finset ℂ} (h : Covers κ a K) (n : ℕ) (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Fine (tile (envelope κ) (overlay n κ a K)) (a/8/4) := by
  let D := overlay n κ a K
  have ho : ∀ i, IsOpen (D i) := overlay_open n hκ a K
  intro U y hy z hz
  obtain ⟨u,hu,h₁⟩ := mem_iUnion₂.mp (h hy.1)
  let i : Labels n a K := .inr (.inl ⟨u,hu⟩)
  have hi : i ∈ code D y := code_mem.mpr (show y ∈ D i from ⟨hy.1,h₁⟩)
  have he : code D y = code D z :=
    ((tile_mem ho).mp hy).2.2.trans ((tile_mem ho).mp hz).2.2.symm
  rw [he] at hi
  have h₂ : z ∈ ball u (a/64) := (show z ∈ D i from code_mem.mp hi).2
  linarith only [dist_triangle_right y z u,mem_ball.mp h₁,mem_ball.mp h₂]

theorem Covers.coarse {K : Finset ℂ} (h : Covers κ a K) (n : ℕ)
    (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a) :
    Fine (tile (envelope κ) (overlay n κ a K)) (a/8) := by
  intro U y hy z hz
  linarith only [h.fine n hκ U y hy z hz,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
