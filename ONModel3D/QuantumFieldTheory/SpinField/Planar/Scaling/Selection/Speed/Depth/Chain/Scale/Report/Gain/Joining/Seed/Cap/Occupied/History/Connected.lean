module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Traverse a connected footprint from the incident site. Only the initial edge uses the coarser distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

open Spherical.Atlas.Gap (outerCost outerCost_pos)
open Real (log)

namespace Cloud

open Reference Finset

variable {I : Type} {G : Gas I} {p : I → Space} {S : Finset I} {H : ℝ}

def Retains (a : Cloud) (p : I → Space) (s : ℝ) (S : Finset I) : Prop :=
  ∀ i ∈ S, a.Contains (p i) s

theorem connected (a : Cloud) (hs : 0 < s) (hc : G.Connected S)
    (hp : ∀ i, ‖p i‖ = 1) (hH : 1 ≤ H)
    (hz : ∀ i j, G.clash i j → dist (p i) (p j) ≤ H*s)
    (hL : 1 ≤ L) (k : a.I) (hk : a.height k ≤ L*s)
    (x : I) (hx : x ∈ S) (he : dist (p x) (a.point k) ≤ L*s) :
    ∃ b : Cloud, Growth a b (tax L + S.card * tax H) ∧ Retains b p s S := by
  let f (T : Finset I) := tax L + T.card * tax H
  have aux (n : ℕ) (T : Finset I) (ht : T.Nonempty) (hu : T ⊆ S)
      (hn : S.card ≤ T.card + n) (b : Cloud) (hb : Growth a b (f T)) (hr : Retains b p s T) :
      ∃ b : Cloud, Growth a b (f S) ∧ Retains b p s S := by
    induction n generalizing T b with
    | zero =>
      have heq := Finset.eq_of_subset_of_card_le hu (by simpa using hn)
      exact ⟨b,heq ▸ hb,heq ▸ hr⟩
    | succ n ih =>
      by_cases heq : T = S
      · exact ⟨b,heq ▸ hb,heq ▸ hr⟩
      obtain ⟨i,hi,j,hj,hj',hij⟩ := Spherical.Projection.Registration.crossing hc ht hu heq
      obtain ⟨l,hl,he'⟩ := hr i hi
      have hm : dist (p j) (b.point l) ≤ H*s := by rw [hl,dist_comm]; exact hz i j hij
      have hd := b.grow l (hp j) hs (he'.trans (le_mul_of_one_le_left hs.le hH)) hm hH
      refine ih (insert j T) (Finset.insert_nonempty ..) (Finset.insert_subset hj hu)
        ?_ _ ((hb.trans hd).raise ?_) ?_
      · rw [Finset.card_insert_of_notMem hj']
        omega
      · unfold f
        rw [Finset.card_insert_of_notMem hj',Nat.cast_add,Nat.cast_one]
        exact le_of_eq (by ring)
      intro m h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨.inr (),rfl,le_rfl⟩
      exact hd.preserve (hr m h)
  refine aux S.card {x} (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr hx)
    (by omega) _ ((a.grow k (hp x) hs hk he hL).raise ?_) ?_
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (tax_nonneg hH))
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact ⟨.inr (),rfl,le_rfl⟩

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
