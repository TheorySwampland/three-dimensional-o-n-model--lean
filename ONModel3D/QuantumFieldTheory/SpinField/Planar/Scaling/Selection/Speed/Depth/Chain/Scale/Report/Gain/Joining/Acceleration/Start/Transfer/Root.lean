module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Pair

/-! Read the normalized root response with one observation for each possible registration site. This includes the original center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Local.Repricing F G c a₀ o g x y}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}

variable {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}

open Network.Volume (Space)
open Precision.Seed (Bare)
open scoped NNReal

variable {b t : ℝ} {θ : Wide} {E : Set (Flow.Family × Space)}

namespace Stage

variable {M : Rates} (A : Stage e s hK hc v M t)
    (h : Ample G T K) (hs : Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val) (hE : MeasurableSet E)

def response (e : Local.Repricing F G c a₀ o g x y) (s : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (b : ℝ) (E : Set (Flow.Family × Space)) (z : ℝ)
    (a : Wide) (w : Fiber G u r X) (V : Site → Values) :=
  (∑ i : Start.Contact.Key G d,
    Start.Contact.exterior s.motor (Start.Contact.raw F o a₀ x z) V (v z)
      (Start.Contact.move e.ends i.1) i.2 (fun m => Shell.mark m w) w.val) +
  RealArc.drift s.motor a₀ x v z * Drift.read w V +
  (∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
    Shell.raw G T (Start.Contact.raw F o a₀ x z) (V (Shell.mark m w))
      (column e s v z) (matrix e s z) (sampled (shrink s) a₀ x z)
      (sampled (RealArc.shell s) a₀ x z) (a,m,w.val) else 0) +
  (∫ y' in Local.region r X, Bulk.display G T b r E (Start.Contact.raw F o a₀ x z) V
    (column e s v z) (matrix e s z) (sampled (shrink s) a₀ x z) w.val y')

set_option maxHeartbeats 800000 in
theorem paired (ha : a₀.val ≤ a.val) (z : ℝ) (hz : A.Small z) (ht : Admissible e s v (t+z))
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X)) (V : Site → Values)
    (hP : ∀ y, Slot.price G a.val y.2.val * P y = amount c y.2.val * V y.1 y.2.val) :
    RootPair (A.bare h hs hb hw hE X) z a c w P (response e s v b E (t+z) a w V) := by
  unfold bare response
  apply RootPair.add
  · apply RootPair.add
    · apply RootPair.add
      · exact Start.Contact.Plan.read s.motor e v A.contact hs hc hw z hz.1 ht.2 a w P V hP
      exact Drift.paired A.drift hw A.drift_one z hz.2.1 a w P V hP
    exact shell_read e s hK hc v h hs a ha hw A.shell_one
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.shell_small)) z hz.2.2.1 ht.1 A.shell w P V hP
  exact bulk_read e s hc v h hs hb ha hw A.bulk_one
    (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.bulk_small)) z hz.2.2.2 ht.1 hE A.bulk w P V hP

theorem reverse (ha : a₀.val ≤ a.val)
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X)) (V : Site → Values)
    (hP : ∀ y, Slot.price G a.val y.2.val * P y = amount c y.2.val * V y.1 y.2.val) :
    RootPair (A.bare h hs hb hw hE X) (-t) a c w P (response e s v b E 0 a w V) := by
  have ht : Admissible e s v (t + -t) := by
    rw [add_neg_cancel]
    exact (admissible e s v).self_of_nhds
  simpa only [add_neg_cancel] using A.paired h hs hb hw hE ha (-t) A.back ht w P V hP

end Stage
end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
