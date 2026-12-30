module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Collar.Extend
import Mathlib.Tactic.Positivity

/-! The variable-width screening estimate in terms of radii
on the original finite set. It covers an empty near endpoint and
the ordinary reading without a prior record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar

open Finset Filter StatisticalMechanics Real UniqueCFT.Entropy
open Equator.Plane (layer place block_empty)
open Strong Success
open scoped Classical
open UniqueCFT.Entropy.PulseWord.Algebra

variable {n d l k : ℕ} {Z P Q M : Finset Sweep.Site}

private theorem only_word (z w : Register k ∅) : z = w := by
  funext i
  have h := (Plane.mem_block.mp i.property).1
  simp at h

theorem port_empty (z : Register k ∅) (x : Space n k) :
    port k (empty_subset (layer n)) z x = x := by
  ext q
  rw [port,recordProjection.apply,ite_eq_left (only_word _ _)]

theorem ordinary (hp : P ⊆ layer n) (hq : Q ⊆ layer n) (x : Space n k) :
    reading (empty_subset (layer n)) hp hq x = Mix.value (part k hp) (part k hq) x := by
  let z : Register k ∅ := fun _ => false
  rw [reading,sum_eq_single z]
  · rw [port_empty]
  · exact fun w _ h => (h (only_word w z)).elim
  · simp

theorem empty (hz : Z ⊆ layer n) (hq : Q ⊆ layer n) (x : Space n k) :
    reading hz (empty_subset (layer n)) hq x ≤ 0 := by
  rw [reading]
  refine Finset.sum_nonpos fun i _ => ?_
  have he := entropy_port (empty_subset (layer n)) (fun _ => false : Register k ∅)
    (port k hz i x)
  rw [port_empty] at he
  exact (Event.value_le (part_factor _ _) (part_apart (disjoint_empty_left ..)) _).trans
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two he)

structure Covered (n d l : ℕ) (Z P Q M : Finset Sweep.Site) : Prop where
  area : M ⊆ layer n
  base : Z ⊆ M
  near : P ⊆ layer n \ Z
  far : Q ⊆ layer n \ Z
  sizes : ∃ (w : ℕ) (r : Sweep.Site → ℝ), Sizes n d l w P r ∧
    (∀ i ∈ P, ∀ j ∈ Q, 11*r i ≤ dist (place i) (place j)) ∧
    (∀ i ∈ P, ∀ j ∈ layer n, dist (place j) (place i) ≤ 10*r i → j ∈ M)

namespace Covered

variable (h : Covered n d l Z P Q M)
include h

theorem hz : Z ⊆ layer n := h.base.trans h.area

theorem hp : P ⊆ layer n := h.near.trans sdiff_subset

theorem hq : Q ⊆ layer n := h.far.trans sdiff_subset

end Covered

theorem uniform (d : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {n l : ℕ} {Z P Q M : Finset Sweep.Site}
      (h : Covered n d l Z P Q M), ∀ t L : ℝ, 1 ≤ t → D*(1+(l:ℝ))+L ≤ t^2 →
      ∀ᶠ k : ℕ in atTop, ∀ Y : Space n k →L[ℂ] Space n k, ‖Y‖ ≤ 1 →
        Y ∈ (part k h.area).commutant →
        reading h.hz h.hp h.hq (Y (vacuum n k)) ≤
          C * (t^3 * ‖Y (vacuum n k)‖^2 + exp (-L)) := by
  obtain ⟨C,D,hC,hD,hs⟩ := screen (d+256)
  refine ⟨C,D,hC,hD,?_⟩
  intro n l Z P Q M h t L ht hL
  rcases P.eq_empty_or_nonempty with h₀|h₀
  · subst P
    have ht' := zero_lt_one.trans_le ht
    exact .of_forall fun k Y _ _ => (empty h.hz h.hq (Y (vacuum n k))).trans (by positivity)
  obtain ⟨w,r,hr,hg,hM⟩ := h.sizes
  have f : Frame n Z P Q (extend h₀ r) :=
    ⟨h₀,h.hz,h.near,h.far,hr.wide h₀,fun i hi j hj =>
      le_trans (mul_le_mul_of_nonneg_left (site_le h₀ r hi) (by norm_num)) (hg i hi j hj)⟩
  have hm : Z ∪ f.gate.D ∪ f.gate.W ⊆ M := by
    rw [f.room_eq]
    refine union_subset h.base fun j hj => ?_
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    obtain ⟨i,hi,he,_⟩ := reach h₀ hh
    exact hM i hi j (mem_sdiff.mp hj).1 he
  refine (hs f (hr.zone h₀) t L ht hL).mono fun k hk Y hY hy => ?_
  exact hk Y hY (anti (part_mono hm) hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar
end
