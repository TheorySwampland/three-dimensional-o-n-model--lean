module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Room
import Mathlib.Tactic.Ring

/-! A bulk expansion consists of a local term at each site and a
single exterior term. Bounded expansions can be used under a second law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Taylor (table logChange)
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {P : Precision} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {i j n k r N : ℕ} {V : Finset Site} {d D : ℝ}

open Feedback (summed)
open Tier (Slim lo)
open Filter
open scoped Topology
variable {f g : ∀ r, Word A r → ℝ} {X Y Z : Hilbert p}

open Critical.Cut (box_subset)
variable {s m I : ℕ}

open Meet.Taylor (loss)
open Carrier.Relative (Calibrated)
open Recovery.Layer.Band.Tree (group combine)
open Real (log)

variable {X₀ : Type} [Fintype X₀] {a : ℕ}
    {u v : Law (Word X₀ N)} {F G : Word X₀ N → ℝ} {g₀ h₀ : Word X₀ s → ℝ}

def bulk (a : ℕ) (g : Word X₀ s → ℝ) (x : Word X₀ N) :=
  ∑ z ∈ box a, placed g N z x

structure Bulk (P : Precision) (u : Law (Word X₀ N)) (k a n i j : ℕ)
    (F : Word X₀ N → ℝ) (g : Word X₀ s → ℝ) : Prop where
  whole : ∀ x, |F x| ≤ P.H^i
  cell : ∀ y, |g y| ≤ P.H^i
  split : ∃ H : Word X₀ N → ℝ, Outside n H ∧ (∀ x, |H x| ≤ P.H^i) ∧
    Moment u k (P.err j) (fun x => F x - bulk a g x - H x)

omit [Fintype X₀] in
theorem bulk_bound (ha : Within P a) (h : ∀ y, |g₀ y| ≤ P.H^i) (x : Word X₀ N) :
    |bulk a g₀ x| ≤ P.H^(i+1) :=
  P.sum_bound _ ha.volume (fun _ _ => placed_bound (P.pow_pos _).le h _ _ x)

omit [Fintype X₀] in
theorem bulk_sub (a : ℕ) (g h : Word X₀ s → ℝ) (x : Word X₀ N) :
    bulk a (fun y => g y - h y) x = bulk a g x - bulk a h x := by
  rw [bulk,bulk,bulk,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold placed
  split <;> simp

theorem Bulk.transfer {e : ℕ} (h : Bulk P u k a n i j F g₀) (hk : 0 < k)
    (ha : Within P a) (hu : Parcel P u v k e) :
    Bulk P v k a n i (max j (i+3+e)+1) F g₀ := by
  obtain ⟨H,hH,hB,hE⟩ := h.split
  refine ⟨h.whole,h.cell,H,hH,hB,hu.apply hE hk (j := i+3) fun x => ?_⟩
  exact (P.abs_sub (P.abs_sub (h.whole x) (bulk_bound ha h.cell x)) (hB x)).trans
    (P.pow_mono (by omega))

theorem Bulk.sub (h : Bulk P u k a n i j F g₀) (h' : Bulk P u k a n i j G h₀) (hk : 0 < k) :
    Bulk P u k a n (i+1) (j+1) (fun x => F x-G x) (fun y => g₀ y-h₀ y) := by
  obtain ⟨H,hH,hB,hE⟩ := h.split
  obtain ⟨J,hJ,hC,hD⟩ := h'.split
  refine ⟨fun x => ?_,fun y => ?_,fun x => H x - J x,
    fun x y e => congrArg₂ (· - ·) (hH x y e) (hJ x y e),fun x => ?_,?_⟩
  · simpa only [max_self] using P.abs_sub (h.whole x) (h'.whole x)
  · simpa only [max_self] using P.abs_sub (h.cell y) (h'.cell y)
  · simpa only [max_self] using P.abs_sub (hB x) (hC x)
  refine ((hE.diff hD hk).relax (by omega : max j j + 1 ≤ j+1)).dom
    fun x => le_of_eq (congrArg abs ?_)
  rw [bulk_sub]
  ring

theorem Bulk.relax {i' j' : ℕ} (h : Bulk P u k a n i j F g₀) (hi : i ≤ i') (hj : j ≤ j') :
    Bulk P u k a n i' j' F g₀ := by
  obtain ⟨H,hH,hB,hE⟩ := h.split
  exact ⟨fun x => (h.whole x).trans (P.pow_mono hi),fun x => (h.cell x).trans (P.pow_mono hi),
    H,hH,fun x => (hB x).trans (P.pow_mono hi),hE.relax hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
