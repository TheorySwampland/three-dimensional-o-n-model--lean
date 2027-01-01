module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Measured
import Mathlib.Tactic.Linarith

/-! A finite overlay of an arbitrary circular list and a fine disk
cover. This construction leaves every prescribed region on the same
partition and does not require fixed centers or a fixed chart radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

structure Listing (V : Set ℂ) (D : ι → Set ℂ) : Prop where
  opened : ∀ i, IsOpen (D i)
  inside : ∀ i, D i ⊆ V
  circles : ∀ i, Circles (frontier (D i))

structure Cover (V : Set ℂ) (b : ℝ) (K : Finset ℂ) : Prop where
  fine : V ⊆ ⋃ z ∈ K, ball z (b/64)

theorem cover (hv : Bornology.IsBounded V) (hb : 0 < b) :
    ∃ K, Cover V b K := by
  classical
  obtain ⟨K,_,hk,ht⟩ := exists_finite_cover_balls_of_isCompact_closure hv.isCompact_closure
    (show 0 < b/64 by linarith only [hb])
  exact ⟨hk.toFinset,by constructor; simpa only [Set.Finite.mem_toFinset] using ht⟩

abbrev Label (ι : Type) (K : Finset ℂ) := ι ⊕ K

def overlay (V : Set ℂ) (D : ι → Set ℂ) (b : ℝ) (K : Finset ℂ) : Label ι K → Set ℂ :=
  Sum.elim D (fun z => V ∩ ball z.val (b/64))

variable {K : Finset ℂ}

omit [DecidableEq ι] [Fintype ι] in
theorem Listing.overlay (h : Listing V D) (ho : IsOpen V) (hc : Circles (frontier V))
    (hb : 0 < b) (K : Finset ℂ) : Listing V (Mesh.overlay V D b K) := by
  constructor
  · rintro (i|z)
    · exact h.opened i
    exact ho.inter isOpen_ball
  · rintro (i|z)
    · exact h.inside i
    exact inter_subset_left
  rintro (i|z)
  · exact h.circles i
  exact hc.frontier_inter (Circles.ball z.val (by linarith only [hb] : 0 < b/64))

omit [DecidableEq ι] [Fintype ι] in
theorem Listing.chart (h : Listing V D) (hm : Seamless M) (ho : IsOpen V)
    (hv : Bornology.IsBounded V) : Cell.Chart M V D :=
  ⟨hm,ho,hv,h.opened,h.inside,fun i => (h.circles i).seam hm isClosed_frontier⟩

theorem Cover.diameter (h : Cover V b K) (d : Listing V D) (ho : IsOpen V)
    (hc : Circles (frontier V)) (hb : 0 < b) :
    Fine (tile V (overlay V D b K)) (b/8/4) := by
  let G := overlay V D b K
  have hg : ∀ i, IsOpen (G i) := (d.overlay ho hc hb K).opened
  intro U y hy z hz
  obtain ⟨a,ha,h₁⟩ := mem_iUnion₂.mp (h.fine hy.1)
  let i : Label ι K := .inr ⟨a,ha⟩
  have hi : i ∈ code G y := code_mem.mpr (show y ∈ G i from ⟨hy.1,h₁⟩)
  have he : code G y = code G z :=
    ((tile_mem hg).mp hy).2.2.trans ((tile_mem hg).mp hz).2.2.symm
  rw [he] at hi
  have h₂ : z ∈ ball a (b/64) := (show z ∈ G i from code_mem.mp hi).2
  linarith only [dist_triangle_right y z a,mem_ball.mp h₁,mem_ball.mp h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
