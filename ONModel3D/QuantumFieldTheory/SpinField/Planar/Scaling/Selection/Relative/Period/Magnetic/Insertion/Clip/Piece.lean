module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Contact
import Mathlib.Tactic.Abel

/-! Partition a region into a regular part and one disjoint contact for each indicated point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Flow.Joint.Density.Annulus (Total total)
open Weak (Approach)
open MeasureTheory Filter
open scoped Topology Classical
variable {J : Type} [CommRing J] [Algebra ℝ J] {ι : Type} [Fintype ι] {f : Point 2 → J}
    {m z δ d c : J} {E : Set (Point 2)} {U : ι → Sphere}
local notation "S" => Weak.region
local notation "W" => width F N

def holes (F : Network.Flow.Frame κ) (N : Tuning κ) (U : ι → Sphere) (i : ι) :=
  Weak.region (U i).1 (F.pit N (U i))

def smooth (F : Network.Flow.Frame κ) (N : Tuning κ) (U : ι → Sphere) (E : Set (Point 2)) :=
  {y | y ∈ E ∧ ∀ i, F.pit N (U i) ≤ radius (y - (U i).1)}

def raw (F : Network.Flow.Frame κ) (N : Tuning κ) (U : ι → Sphere)
    (f : Point 2 → J) (j : ℕ) (y : Point 2) :=
  if ∀ i, width F N j * (U i).2.val < radius (y - (U i).1) then f y else 0

local notation "P" => holes F N U

theorem smooth_measurable (F : Network.Flow.Frame κ) (N : Tuning κ)
    (U : ι → Sphere) (h : MeasurableSet E) : MeasurableSet (smooth F N U E) := by
  unfold smooth
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact h.inter (MeasurableSet.iInter fun i => measurableSet_le measurable_const
    ((Stress.Geometry.continuous_radius.comp (continuous_id.sub continuous_const)).measurable))

omit [Fintype ι] in
theorem smooth_free {y : Point 2} (h : ∀ i, y ∉ P i) (he : y ∈ E) :
    y ∈ smooth F N U E := ⟨he,fun i => le_of_not_gt (h i)⟩

theorem small {j : ℕ} (hj : 0 < j) (g : Sphere) :
    width F N j * g.2.val < F.pit N g := by
  rw [width_apply,shrinking]
  exact mul_lt_of_lt_one_right (show 0 < F.pit N g from (resize (F.finer _) g).2.property)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (one_lt_pow₀ F.period_gt F.long_pos) hj.ne'))

omit [Algebra ℝ J] in
theorem raw_free {y : Point 2} {j : ℕ} (hj : 0 < j) (h : ∀ i, y ∉ P i) :
    raw F N U f j y = f y :=
  ite_eq_left (fun i => (small hj (U i)).trans_le (le_of_not_gt (h i)))

variable (hd : Pairwise (fun i k => Disjoint (holes F N U i) (holes F N U k))) (hs : ∀ i, holes F N U i ⊆ E)

include hd in
omit [Algebra ℝ J] in
theorem raw_inside {y : Point 2} {j : ℕ} (hj : 0 < j) {i : ι} (h : y ∈ P i) :
    raw F N U f j y =
      Weak.carve f (U i).1 (F.pit N (U i)) F.ratio.val j y := by
  have he : (∀ k, width F N j * (U k).2.val < radius (y - (U k).1)) ↔
      shrinking (F.pit N (U i)) F.ratio.val j < radius (y - (U i).1) := by
    rw [← width_apply]
    refine ⟨fun ht => ht i,fun ht k => ?_⟩
    by_cases hh : i = k
    · exact hh ▸ ht
    exact (small hj (U k)).trans_le (le_of_not_gt fun hk => Set.disjoint_left.mp (hd hh) h hk)
  simp only [raw,Weak.carve,he]

include hd hs in
omit [Algebra ℝ J] in
theorem raw_eq {j : ℕ} (hj : 0 < j) (f : Point 2 → J) (y : Point 2) :
    E.indicator (raw F N U f j) y =
    (smooth F N U E).indicator f y + ∑ i, (P i).indicator
      (Weak.carve f (U i).1 (F.pit N (U i)) F.ratio.val j) y := by
  by_cases hy : ∃ i, y ∈ P i
  · obtain ⟨i,hi⟩ := hy
    have hz : y ∉ smooth F N U E := fun hz => (hz.2 i).not_gt hi
    rw [Set.indicator_of_mem (hs i hi),Set.indicator_of_notMem hz,zero_add,
      sum_eq_single i,Set.indicator_of_mem hi]
    · exact raw_inside hd hj hi
    · exact fun k _ hki => Set.indicator_of_notMem
        (fun hk => Set.disjoint_left.mp (hd hki) hk hi) _
    simp
  push Not at hy
  rw [sum_eq_zero (fun i _ => Set.indicator_of_notMem (hy i) _),add_zero]
  by_cases he : y ∈ E
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem (smooth_free hy he),raw_free hj hy]
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem (show y ∉ smooth F N U E from fun h => he h.1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
