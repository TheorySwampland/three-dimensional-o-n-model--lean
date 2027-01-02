module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Buffer

/-! The initial guard fits in a box of width linear in the order. Among the successive shells one avoids all newly activated sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {H A Z U Y₀ Y₁ : Finset Site} {n : ℕ}

variable {p d : ℕ}

theorem free_shell (p d n : ℕ) (A : Finset Site) (ha : A.card ≤ n) :
    ∃ q : ℕ, p ≤ q ∧ q+d ≤ p+(n+1)*d ∧ ∀ i ∈ A, i ∈ box (q+d) → i ∈ box q := by
  induction n generalizing p A with
  | zero =>
    have hz : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    exact ⟨p,le_rfl,by simp,fun i hi => (notMem_empty _ (hz ▸ hi)).elim⟩
  | succ n ih =>
    by_cases h : ∀ i ∈ A, i ∈ box (p+d) → i ∈ box p
    · exact ⟨p,le_rfl,Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _,h⟩
    push Not at h
    obtain ⟨i,hi,hh,_⟩ := h
    have hk : (A.erase i).card ≤ n := by rw [card_erase_of_mem hi]; omega
    obtain ⟨q,hq,hu,h₁⟩ := ih (p+d) (A.erase i) hk
    refine ⟨q,(Nat.le_add_right ..).trans hq,?_,fun j hj hj' => ?_⟩
    · rw [Nat.succ_mul (n+1)]
      omega
    · by_cases e : j = i
      · subst j
        exact Critical.Cut.box_subset hq hh
      exact h₁ j (mem_erase.mpr ⟨e,hj⟩) hj'

theorem box_buffered (hr : 0 < r) (hd : (u+u)+(u+u) ≤ r*d)
    (hv : box (p+(n+1)*d) ⊆ V) (hy : Disjoint (box (p+(n+1)*d)) Y) :
    Buffered r u n (box p) Y V := by
  intro A ha
  obtain ⟨q,hp,hq,he⟩ := free_shell p d n A ha
  have hm := box_margin (p := q) (u := u+u) hr hd
  have ht := Critical.Cut.box_subset hq
  refine ⟨box q,Critical.Cut.box_subset hp,(hm.sub.trans ht).trans hv,
    fun i hi j hj hj' => hm.gap i hi j (fun h => ?_)⟩
  rcases hj with h₁|h₁
  · rcases mem_union.mp h₁ with h₂|h₂
    · exact disjoint_left.mp hy (ht h) h₂
    exact hj' (he j h₂ h)
  exact h₁ (hv (ht h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
