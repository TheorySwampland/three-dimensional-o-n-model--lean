module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Growth
import Mathlib.Tactic.Positivity

/-! The restricted belt primitive exists for any paired state.
Only the algebras belonging to the belt need to lie in the testing
algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Refined.Blend (Growth fee)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x : H} {U : Motion H} {F : H → ℝ} {L : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {S N A B : Finset ι} {f : Finset ι → ℝ} {test : ι → ι → Prop} {C : ℝ}

open Set Metric
variable {W : Set ℂ → VonNeumannAlgebra H} {V E T : Set ℂ} {d κ a : ℝ}
    {D : ι → Set ℂ} {i j : Finset ι} {Z : Finset (Finset ι)}
    {l : Finset (Finset ι) → ℝ}

variable [TopologicalSpace.SeparableSpace H] {u : Cyclic L Ω} {v : Cyclic L.commutant Ω}
    {z : H}

theorem atom (h : Cell.Chart W V D)
    (ha : Circles (frontier V)) (hc : ∀ i, Circles (frontier (D i))) (he : Resolves V D E)
    (hd : 0 < d) (hf : Cell.Fine (tile V D) (d/4)) (g : Read.Dyadic.Detects W Ω)
    (hl : ∀ c ∈ E, W (ball c (2*d)) ≤ L) (hi : W E ≤ L)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hp : Quarter.Pairs u v x z 1) :
    Valuation.Finite (Cell.apart (tile V D) d) (· ⊆ index V D E) (algebra W V D) x := by
  refine ⟨fun hs ht => ht.trans hs,?_⟩
  intro U i j ht
  rcases (tile V D i).eq_empty_or_nonempty with hu|⟨c,hh⟩
  · have h₁ : algebra W V D {i} = algebra W V D ∅ := by
      rw [algebra,pack_single,hu,algebra]
      simp [Cell.pack]
    rw [Valuation.observed,h₁,← Valuation.observed,h.partition.empty hx ht.right]
    exact ENNReal.zero_ne_top
  have he' : i ∈ index V D E := ht.valid (Finset.mem_union.mpr
    (.inl (Finset.mem_union.mpr (.inr (Finset.mem_singleton_self i)))))
  obtain ⟨N,hn,hg⟩ := Transverse.geometry h ha hc hd hf
    (U := U) (i := i) (j := j) ⟨trivial,ht.left,ht.right,ht.apart⟩ hh
  obtain ⟨C,hC,hg'⟩ := Plate.geometry g hg hd (hl _ (he.piece he' hh))
  have hm (k : Finset ι) : algebra W V D {k} = W (tile V D k) := by rw [algebra,pack_single]
  rw [hn,← hm,← hm] at hg'
  let J := algebra W V D
  have hs : Disjoint ({j} : Finset _) {i} := Finset.disjoint_singleton.mpr
    (ht.apart _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _)).1.symm
  have ht' : Form.Triple (J U) (J {j}) (J {i}) :=
    ⟨h.partition.matrix _,h.partition.matrix _,h.partition.matrix _,
      h.partition.local_comm ht.right,h.partition.local_comm ht.left,h.partition.local_comm hs⟩
  have h₁ : join (join (J U) (J {j})) (J {i}) ≤ L := by
    unfold J
    rw [← h.partition.union,← h.partition.union,Finset.union_right_comm]
    refine le_trans ?_ hi
    rw [← he.algebra_eq h]
    exact h.net.planar.isotone (fun y hy => by
      obtain ⟨k,hk,hk'⟩ := Cell.mem_pack.mp hy
      exact Cell.mem_pack.mpr ⟨k,ht.valid hk,hk'⟩)
  have hm' := (domain hΩ hx hp hg' hC ht' h₁).charge (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm))
  rw [Read.Mix.direction_unit hx] at hm'
  rw [observed,h.partition.union]
  exact hm'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end
