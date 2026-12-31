module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Part
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the finite sequence of slit bounds. The remaining arm
is covered by the remaining balls at every stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece

open Set Metric Clearance
open scoped Topology Classical

variable {s R : ℝ} {i j : ℂ × ℝ} {K J L : Finset (ℂ × ℝ)} {n m : ℕ}
    {P : Finset ℂ} {p z : ℂ} {N S T : Set ℂ}

open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Dyadic (Detects)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {Y : H →L[ℂ] H} {u C : ℝ}

variable [TopologicalSpace.SeparableSpace H]

theorem Row.sum (h : Row L p s N S T) (w : Seamless M)
    (f : Fine s (Clearance.width m) R) (g : Family L s R m)
    (hc : Test M x m p s C) (hC : 0 ≤ C) (hy : ‖x‖ = 1)
    (hj : J ⊆ L) (hk : ∀ i ∈ J, i.2 ≤ 3*s/128)
    (hl : ∀ z ∈ S, ∃ i ∈ J, z ∈ ball i.1 i.2) :
    charge M x N S T ≤ ENNReal.ofReal (J.card * C) := by
  induction J using Finset.induction_on generalizing N S with
  | empty =>
    have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by simpa using hl z hz
    subst S
    rw [h.empty w hy]
    exact bot_le
  | insert i J hi ih =>
    have hs := f.pos
    have hi' := hj (Finset.mem_insert_self i J)
    have hr := (pow_pos hs 4).trans_le (g.lower i hi')
    have ha := h.first hi'
    have hb := h.next hs hi'
    have h₁ := ha.part w f g hc hy (by
      intro z hz v hv
      linarith only [mem_ball.mp hz.2,mem_ball.mp hv.2,dist_triangle_right z v i.1,
        hk i (Finset.mem_insert_self ..),hs])
    have h₂ := ih hb (fun _ h => hj (Finset.mem_insert_of_mem h))
      (fun _ h => hk _ (Finset.mem_insert_of_mem h)) (by
        intro z hz
        obtain ⟨j,hj,hz'⟩ := hl _ hz.1
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact (hz.2 (subset_closure hz')).elim
        exact ⟨_,hj,hz'⟩)
    rw [h.split w hy hs hi' hr]
    refine (add_le_add h₁ h₂).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem Row.whole (h : Row K p s N S T) (w : Seamless M)
    (f : Fine s (Clearance.width (n+P.card)) R) (hw : s^4 ≤ Clearance.width (n+P.card)*(s/8))
    (g : Family K s R n) (hp : Cover P)
    (hc : Test M x (n+P.card) p s C) (hC : 0 ≤ C) (hy : ‖x‖ = 1) :
    charge M x N S T ≤ ENNReal.ofReal (P.card * C) := by
  obtain ⟨J,hJ,hL⟩ := pads f hw g le_rfl p
  have hk : K ⊆ K ∪ J := Finset.subset_union_left
  have hl : Row (K ∪ J) p s N S T :=
    { h with edge₀ := h.edge₀.mono hk, edge₁ := h.edge₁.mono hk }
  refine (hl.sum w f hL hc hC hy Finset.subset_union_right
    (fun i hi => (hJ.size _ hi).2.le) (fun _ hz => hJ.cover hp f.pos (h.near _ hz))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ.count) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece
