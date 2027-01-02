module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Payment

/-! Transpose the true one-cell action to a bounded test on each coefficient of the passive letter. Both contributions use the same terminal table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow MeasureTheory Filter
open Network.Flow.Room (Ample)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Support (Space Fiber Carrier)
open Precision.Seed (Bare)
open scoped Classical Topology NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η θ χ : Wide}
    {r u v b K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {Z : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {vel : ℝ → Fin d → ℝ} {M : Rates} {m : ℝ}
    (A : Seam.Full e Z hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (hχ : θ.val < χ.val)
    (hu : r/2 ≤ u) (hv : 0 ≤ v) (hg : u+v < r) {P Q : ℝ}
    {i : Site} {U : ℝ → Space G v r {i}} {ρ : ℝ≥0}

open Acceleration.Start.Local (site region)
variable {X : Finset Site} {a : Wide} {E : Set (Flow.Family × Network.Volume.Space)}

def responseTest (a : Wide) (i : Site) (w : Fiber G u r X)
    (f : Table.Map (Site × Fiber G u r X)) (k : ℕ) :=
  charge (single A h hs hb hw v i) hχ (passive_le hu hg) (front a θ w.val i f) k +
    after v i a χ w.val f ((outer A h hs hb hw v i X).run a k w)

theorem responseTest_at (a : Wide) (i : Site) (w : Fiber G u r X)
    (f : Table.Map (Site × Fiber G u r X)) (k : ℕ) (z : Fiber G v r {i}) :
    Slot.price G χ.val z.val * responseTest A h hs hb hw hχ hu hg a i w f k z =
      Slot.price G θ.val z.val *
        N.eval _ ((single A h hs hb hw v i).run θ k (enlarge G r i (passive_le hu hg) z))
          (N.pre Prod.snd measurable_snd (front a θ w.val i f)) +
      Slot.price G a.val w.val * N.eval _ ((outer A h hs hb hw v i X).run a k w)
        (N.pre Prod.snd measurable_snd (probe a χ f z)) := by
  change Slot.price G χ.val z.val *
    (charge (single A h hs hb hw v i) hχ (passive_le hu hg) (front a θ w.val i f) k z +
      after v i a χ w.val f ((outer A h hs hb hw v i X).run a k w) z) = _
  rw [mul_add,charge_at,after_at]

theorem inner_paid (a : Wide) (gU : Motion P Q U) (j : ℕ)
    (w : Fiber G u r X) (f : Table.Map (Site × Fiber G u r X)) :
    Slot.price G a.val w.val *
        attach G u r i true θ (inner A h hs hb hw hχ hu hg gU j) (Shell.test f i) (a,w.val) =
      N.eval _ (gU.slope.z j) (cash hχ (passive_le hu hg) (front a θ w.val i f)) +
      ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j, N.eval _ (gU.original.z p.2)
        (charge (single A h hs hb hw v i) hχ (passive_le hu hg) (front a θ w.val i f) p.1) := by
  rw [← front_eval,inner_exact,map_add,map_sum,_root_.add_apply,_root_.sum_apply,
    cash_eval]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => charge_eval ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
