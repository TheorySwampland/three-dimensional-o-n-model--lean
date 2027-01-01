module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Contact
import Mathlib.Tactic.Abel

/-! Combine the regular region, the finite contact subtractions and the same number of drift terms. -/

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

open Flow.Joint.Density (Sums)

theorem of_indicator {f : ℕ → Point 2 → J} (h : MeasurableSet E)
    (ha : Approach Set.univ (fun l => E.indicator (f l)) c) :
    Approach E f c := by
  intro μ
  have he (n) : (fun z => μ (E.indicator (f n) z)) = E.indicator (fun z => μ (f n z)) := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  simpa only [he,integrableOn_univ,Measure.restrict_univ,integrable_indicator_iff h,
    integral_indicator h] using ha μ

def subtract (F : Network.Flow.Frame κ) (N : Tuning κ) (U : ι → Sphere)
    (f : Point 2 → J) (c : ℕ → J) (z : J) (n : ℕ) (y : Point 2) :=
  raw F N U f n y - (∑ i, unitTest F N (U i) y) • (c n * z)

variable (hd : Pairwise (fun i k => Disjoint (holes F N U i) (holes F N U k)))
    (hs : ∀ i, holes F N U i ⊆ E)

include hd hs in
theorem split_sub {j : ℕ} (hj : 0 < j) (f : Point 2 → J) (c : ℕ → J) (z : J) (y : Point 2) :
    E.indicator (subtract F N U f c z j) y =
      (smooth F N U E).indicator f y + ∑ i,
        ((holes F N U i).indicator (Weak.carve f (U i).1 (F.pit N (U i)) F.ratio.val j) y -
          unitTest F N (U i) y • (c j * z)) := by
  rw [sum_sub_distrib,← add_sub_assoc,← raw_eq hd hs hj,← Finset.sum_smul]
  by_cases he : y ∈ E
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
    rfl
  have hz (i : ι) (_ : i ∈ univ) : unitTest F N (U i) y = 0 :=
    Classical.byContradiction fun hn => he (hs i (support hn))
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem he,sum_eq_zero hz,zero_smul,sub_zero]

local notation "P" => Weak.peel
include hd hs in
theorem region (he : MeasurableSet E) (hr : Total (smooth F N U E) f c)
    {v : ι → J} (ht : ∀ i j, Total (P (U i).1 (F.pit N (U i)) F.ratio.val j) f
      (total (P (U i).1 (F.pit N (U i)) F.ratio.val j) f))
    (hv : ∀ i, Sums (fun j => total (P (U i).1 (F.pit N (U i)) F.ratio.val j) f - m*z)
      (v i + δ*z)) (d : J) :
    Approach E (subtract F N U f (fun j => j • m + δ + d) z)
      (c + ∑ i, v i - Fintype.card ι • (d*z)) := by
  refine of_indicator he ?_
  have hx := Approach.fixed (Weak.indicator hr (smooth_measurable F N U he))
  have hh := Approach.sum univ (fun i _ =>
    contact_limit (F := F) (N := N) (g := U i) (d := d) (ht i)
      (one_lt_pow₀ F.period_gt F.long_pos) (hv i))
  rw [sum_sub_distrib,sum_const,card_univ] at hh
  rw [add_sub_assoc]
  refine (hx.add hh).congr ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Eventually.of_forall fun y => (split_sub hd hs hn f (fun j => j • m + δ + d) z y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
