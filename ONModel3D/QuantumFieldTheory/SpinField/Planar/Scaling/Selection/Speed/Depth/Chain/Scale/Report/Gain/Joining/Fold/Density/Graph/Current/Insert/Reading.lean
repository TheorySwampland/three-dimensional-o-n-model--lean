module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Ready
import Mathlib.Tactic.Ring

/-! On a clear sphere the recent readings are a direct convolution in the original template colors. Their lower index is the absolute reference time plus the relative shell time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Joint.Change (solution)
open Network.Flow.Joint.Density (solution_rates unknown_form)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {α u : Wide} {τ : ℝ}
variable {δ ε ρ : ℝ}
open Real (exp)
open Time (Margin)
open Meet Selection.Path Selection.Path.Series Move
open Meet.Resolvent (Sequence)
open Network.Flow.Joint.Density (bridgeMatrix)
open PowerSeries (coeff)
open WordJet (Direction)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}

open Flow.Mark (Book Space)
open Reconcile
variable (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    {p : Hulled} {U : Family ℕ X (X →L[ℝ] (ι → ℝ))}
    (hf : Flow.Fit F) (hc : Flow.Room.ClearAt F p.1 p.2)
    (hp : Flow.Slot.Placement F (1/3)) (ha : Flow.Room.Ample F N F.bound)

def measuredValue (p : Hulled) (m : ℕ) (i : ι) :=
  value s (Limb.observation b F L) (Dynamic.dual b L (F.sink (m+1) p.2)) p m i

theorem grow_at (Z : Flow.Family → Direction) (G : Flow.Sphere → Matrix κ κ Direction) (m : ℕ) (i : ι) :
    value s Z (G (F.sink (m+1) p.2)) p m i =
      ∑ c, PowerSeries.C (s.spread (c,i)) * Limb.grow F Z G p.1 p.2 m c := rfl

include hp ha in
theorem reading (m : ℕ) (i : ι) :
    measuredValue s b L p m i = ∑ c, PowerSeries.C (s.spread (c,i)) *
      Touch.reader b L (Dynamic.dual b L) hf hc (Limb.current b F L p.2 m c) := by
  refine (grow_at s (Limb.observation b F L) (Dynamic.dual b L) m i).trans ?_
  exact Finset.sum_congr rfl fun c _ =>
    congrArg (PowerSeries.C (s.spread (c,i)) * ·) (Limb.grow_eq b L hf hc hp ha m c).symm

include hp ha in
theorem recent (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : Family ℕ X (X →L[ℝ] (ι → ℝ))) (t : ℕ) (a : ℤ) (x y : X) (m k : ℕ) :
    Relay.Era.recent
      (fun l c q => coeff q (Touch.reader b L (Dynamic.dual b L) hf hc (Limb.current b F L p.2 l c)))
      (Phase.spread s R U t (a+phase F p) x y) m k =
    ∑ e ∈ range (k+1), ∑ l ∈ range m, ∑ i,
      coeff e (measuredValue s b L p l i) *
        Phase.column R U (Time.index F.long (phase F p) l + a) t (k-e) (fun _ => x) y i := by
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun l _ => ?_
  have ht : a + phase F p - ↑((l+1)*F.long) = Time.index F.long (phase F p) l + a := by
    rw [Time.index,Nat.mul_comm]
    omega
  simp only [Phase.spread,ht,reading s b L hf hc hp ha,map_sum,PowerSeries.coeff_C_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
