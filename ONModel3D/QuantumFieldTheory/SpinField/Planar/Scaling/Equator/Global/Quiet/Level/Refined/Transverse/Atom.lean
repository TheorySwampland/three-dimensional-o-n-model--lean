module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Piece
import Mathlib.Tactic.Linarith

/-! For each two-atom measurement the condition may be replaced by
a regular open region with the same algebra. The resulting transverse
circle has a fixed clearance from both measured atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Cell (pack tile algebra)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Set ℂ} {D : ι → Set ℂ}
    {U : Finset (Finset ι)} {i j : Finset ι}

omit [Fintype ι] in
theorem pack_single (A : Set ℂ) (D : ι → Set ℂ) (i : Finset ι) :
    pack (tile A D) {i} = tile A D i := by
  simp [pack]

theorem pack_disjoint (h : Cell.Chart M A D) (hi : i ∉ U) :
    Disjoint (pack (tile A D) U) (tile A D i) := by
  have p := Cell.pieces h.open_base h.bounded h.opened
  refine disjoint_left.mpr ?_
  intro y hy hz
  obtain ⟨k,hk,ht⟩ := Cell.mem_pack.mp hy
  exact disjoint_left.mp (p.separate k i (fun he => hi (he ▸ hk))) ht hz

/-- A local geometry for a true measured triple, including all its
clearances and the transverse cut on the conditioning region. -/
structure Geometry (N S T : Set ℂ) (c : ℂ) (d : ℝ) : Prop where
  open_base : IsOpen N
  bounded_base : Bornology.IsBounded N
  open_left : IsOpen S
  bounded_left : Bornology.IsBounded S
  open_right : IsOpen T
  bounded_right : Bornology.IsBounded T
  left : Disjoint N S
  right : Disjoint N T
  center : c ∈ S
  inner : S ⊆ closedBall c (d/4)
  outer : T ⊆ (closedBall c d)ᶜ
  across : Nonempty (Crossing N c d)

theorem geometry (h : Cell.Chart M A D) (ha : Circles (frontier A))
    (hd : ∀ i, Circles (frontier (D i))) (hr : 0 < d) (hf : Cell.Fine (tile A D) (d/4))
    (ht : Valuation.Cut (Cell.apart (tile A D) d) (fun _ => True) U {i} {j})
    (hc : c ∈ tile A D i) :
    ∃ N, M N = algebra M A D U ∧
      Geometry N (tile A D i) (tile A D j) c d := by
  obtain ⟨he,hg⟩ := from_chart h ha hd U c hr
  have p := Cell.pieces h.open_base h.bounded h.opened
  have hb : Bornology.IsBounded (pack (tile A D) U) :=
    (Bornology.isBounded_biUnion_finset U).mpr fun k _ => p.bounded k
  have hi := pack_disjoint h (Finset.disjoint_singleton_right.mp ht.left)
  have hj := pack_disjoint h (Finset.disjoint_singleton_right.mp ht.right)
  refine ⟨_,he,isOpen_interior,hb.closure.subset interior_subset,p.opened _,p.bounded _,
    p.opened _,p.bounded _,(hi.closure_left (p.opened i)).mono_left interior_subset,
    (hj.closure_left (p.opened j)).mono_left interior_subset,hc,?_,?_,hg⟩
  · exact fun _ hz => mem_closedBall.mpr (hf _ _ hz _ hc)
  intro y hy
  have hl := (ht.apart i (Finset.mem_singleton_self _) j (Finset.mem_singleton_self _)).2 c hc y hy
  exact fun he => hl.not_ge ((dist_comm c y).trans_le (mem_closedBall.mp he))

theorem finite_of_geometry (h : Cell.Chart M A D) (ha : Circles (frontier A))
    (hd : ∀ i, Circles (frontier (D i))) (hr : 0 < d) (hf : Cell.Fine (tile A D) (d/4))
    {Ω : H} (hx : ‖Ω‖ = 1)
    (hc : ∀ N S T c, Geometry N S T c d →
      chargeAt Ω (M N) (join (M N) (M T)) (M S) ≠ ⊤) :
    Valuation.Finite (Cell.apart (tile A D) d) (fun _ => True) (algebra M A D) Ω := by
  refine ⟨fun _ _ => trivial,?_⟩
  intro U i j ht
  rcases (tile A D i).eq_empty_or_nonempty with he|⟨c,hh⟩
  · have hu : algebra M A D {i} = algebra M A D ∅ := by
      rw [algebra,pack_single,he,algebra]
      simp [pack]
    rw [Valuation.observed,hu,← Valuation.observed,h.partition.empty hx ht.right]
    exact ENNReal.zero_ne_top
  obtain ⟨N,hn,hg⟩ := geometry h ha hd hr hf ht hh
  rw [Valuation.observed,h.partition.union,← hn]
  have he (i : Finset ι) : algebra M A D {i} = M (tile A D i) := by rw [algebra,pack_single]
  rw [he,he]
  exact hc _ _ _ _ hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
