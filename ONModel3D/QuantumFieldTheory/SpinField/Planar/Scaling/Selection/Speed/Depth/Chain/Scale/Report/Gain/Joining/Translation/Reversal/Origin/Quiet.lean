module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Empty

/-! A quiet empty kernel gives the exact projected history. Its positive coefficients vanish before summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r ∅ η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥(∅ : Finset Site) → A)


open Acceleration.Support (Layout point unit)
open Activation.Route.Trace (Quiet reverse_zero)
set_option maxHeartbeats 1000000

def nullMark (F : Frame κ) (u r : ℝ) : Mark F u r ∅ :=
  (∅,unit F u r ∅)

theorem null_quiet
    (he : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i,
      D.run a i (unit F u r ∅) = 0) : Quiet (marked D) (nullMark F u r) := by
  intro a ha hb i
  change D.visit a i (∅,unit F u r ∅) = 0
  rw [Bare.visit,he a ha hb i,map_zero]

omit [Fintype A] in
theorem null_input : labelledSource S v J U W t c 0 = (marked D).atom θ (nullMark F u r) := by
  rw [labelledSource,empty_polynomial,Seed.stamp,point,map_smul,N.reindex_dirac]
  rfl

omit [Fintype A] in
theorem null_succ (i : ℕ) : labelledSource S v J U W t c (i+1) = 0 := by
  rw [labelledSource,Seed.polynomial,_root_.sum_apply]
  refine sum_eq_zero fun z _ => ?_
  have h := mem_powersetCard.mp z.property
  have h₀ := Subset.antisymm h.1 (empty_subset _)
  have h₁ := h.2
  rw [h₀,card_empty] at h₁
  exact (Nat.succ_ne_zero i h₁.symm).elim

omit [Fintype A] in
theorem null_row (hq : Quiet (marked D) (nullMark F u r)) (n : ℕ) :
    t^n • Seed.project F u r ∅ ((marked D).reverse (labelledSource S v J U W t c) n) =
      if n = 0 then point η (unit F u r ∅) else 0 := by
  cases n with
  | zero =>
    rw [ite_eq_left rfl,pow_zero,one_smul,reverse_zero _ (null_input D S v J U W t c),
      atom,Seed.project,map_smul,N.push_dirac,Seed.completeTag,
      ite_eq_left (show (nullMark F u r).1 = ∅ from rfl),one_smul]
    rfl
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),hq.reverse (null_input D S v J U W t c)
      (null_succ S v J U W t c) (Nat.succ_pos _),map_zero,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
