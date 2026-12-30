module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Occurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Rounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area.Crowd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Tail

/-! A marked step has a local event with small mass for both laws. Too many marks force a separated selection on the same table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Clump (crowded)
open Real

variable {A B : Type} {d t b c p : ℝ} {h s k : ℕ} {S T : Finset Site}

theorem Readable.charge {P M : Pair} (a : Readable M P) (hd : M.moment 2 ≤ d)
    (ht : 0 < t) (ht' : t ≤ 1) :
    P.mass t ≤ 2 * (d/(t/4)^2) := by
  obtain ⟨K,hK,hR,hE⟩ := a
  have hm : P.moment 2 ≤ M.moment 2 := moment_postprocess K hK hR
    (fun y hy => (hE y hy).1) (fun y hy => (hE y hy).2.1) _
  exact (mass_le P ht.le ht').trans (mul_le_mul_of_nonneg_left
    ((badMass_moment P (by positivity)).trans
      (div_le_div_of_nonneg_right (hm.trans hd) (sq_nonneg _))) zero_le_two)

variable [Fintype A] [MeasurableSpace A]

theorem risk_chance (z z' : Letters A) (E : Set (Pattern A S)) :
    risk (data z z' S) (fun x => x ∈ E) = chance z S E + chance z' S E := by
  rw [risk,sum_add_distrib]
  rfl

theorem SelectionBound.both {z z' : Letters A}
    (a : SelectionBound z h s k b p c) (a' : SelectionBound z' h s k b p c)
    (hg : Buffered T S h) (hS : (S.card:ℝ) ≤ b)
    (E : Site → Set (Pattern A S)) (hl : ∀ i ∈ T, Local (window h i) fun x => x ∈ E i)
    (he : ∀ i ∈ T, risk (data z z' S) (fun x => x ∈ E i) < p) :
    risk (data z z' S) (fun x => x ∈ crowded T s k E) ≤ c+c := by
  rw [risk_chance]
  have he' (i) (hi : i ∈ T) := (risk_chance z z' (E i)).symm.trans_lt (he i hi)
  exact add_le_add (a hg hS E hl (fun i hi => lt_of_le_of_lt
    (le_add_of_nonneg_right (chance_nonneg z' _)) (he' i hi)))
    (a' hg hS E hl (fun i hi => lt_of_le_of_lt
      (le_add_of_nonneg_left (chance_nonneg z _)) (he' i hi)))

variable [Fintype B] [Nonempty A] [Nonempty B] [MeasurableSpace B]
    {z z' : Letters (A × B)}

private def mark (z z' : Letters (A × B)) (S : Finset Site) (h : ℕ) (t : ℝ)
    (J : Site → Finset Site) (i : Site) : Set (Pattern (A × B) S) :=
  {x | 0 < badge (data z z' S) t (shown (J i)) (symbol i) (nearby (window h i)) x}

private theorem mark_local (J : Site → Finset Site) {i : Site} (hi : i ∈ S) :
    Local (window h i) fun x => x ∈ mark z z' S h t J i := by
  intro x y hxy
  have he := joint_local hi (window_self h i) (J i) x y hxy
  exact congrArg (fun e => 0 < failed (data z z' S) t
    (nearby (window h i) ∘ shown (J i)) (symbol i) e) he

private theorem mark_subset (J : Site → Finset Site) (x : Pattern (A × B) S)
    (hx : k*volume s < ∑ i ∈ T,
      badge (data z z' S) t (shown (J i)) (symbol i) (nearby (window h i)) x) :
    x ∈ crowded T s k (mark z z' S h t J) := by
  have he := badge_card (D := data z z' S) (t := t) T (fun i => shown (J i)) symbol
    (fun i => nearby (window h i)) x
  rw [he] at hx
  refine Area.select _ s k (hx.le.trans (card_le_card ?_))
  intro i hi
  exact mem_filter.mpr (mem_filter.mp hi)

variable [MeasurableSingletonClass A] [MeasurableSingletonClass B]

set_option maxHeartbeats 500000 in
theorem sparse_of_selection {M : Pair}
    (a : SelectionBound z h s k b p c) (a' : SelectionBound z' h s k b p c)
    (hd : M.moment 2 ≤ d) (hn : Near M z z' h)
    (hg : Buffered T S h) (hS : (S.card:ℝ) ≤ b)
    (ht : 0 < t) (ht' : t ≤ 1) (hp : 4 * (d/(t/4)^2) < p) :
    SparseAt z z' h T S t (k*volume s) (c+c) := by
  intro J _
  refine (risk_mono (P := data z z' S) (fun x _ hx => mark_subset J x hx)).trans
    (a.both a' hg hS (mark z z' S h t J) (fun i hi => mark_local J (hg.subset hi)) ?_)
  intro i hi
  have hu := (hn i).trans (local_data z z' (joint_local (hg.subset hi) (window_self h i) (J i)) (hg i hi))
  have hv := (hn i).trans (local_data z z' (prior_local _ (J i)) (hg i hi))
  refine lt_of_le_of_lt (badge_risk (data z z' S) t (shown (J i)) (symbol i) (nearby (window h i))) ?_
  refine lt_of_le_of_lt (add_le_add (hu.charge hd ht ht') (hv.charge hd ht ht')) ?_
  linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
