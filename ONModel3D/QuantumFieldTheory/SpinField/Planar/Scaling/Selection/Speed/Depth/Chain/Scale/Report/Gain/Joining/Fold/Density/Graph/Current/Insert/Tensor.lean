module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Grow

/-! At the inner time, pair the inverse with a single template color. The time of the old diagram is still free. -/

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

abbrev Dual (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (α : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone)) :=
  Line.Source l w v q (Prod.fst : ℤ × κ × κ → ℤ) (fun _ => 1)
    (fun z b => s.twin.map (F.put o α.width z) (α,b.2))
    (fun t n x b => Arm.inverse (bridgeMatrix F (Read.word o α R q t n x b.1) 0)
      b.2.1 b.2.2)

def tensor {J : Type} [Semiring J] (C : ℝ →+* J) (M : κ → κ → J)
    (b : Fin F.ends.count) (i : ι) :=
  ∑ a, C (F.ends.right a b) * ∑ c, C (s.spread (c,i)) * M a c

def dualAt (α : Wide) (z : Table.Map F.Tone) (a c : κ) :=
  s.twin.map (F.put o α.width z) (α,a,c)

def actual (o : F.Tables) (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (t n : ℕ) (x : X) (a : ℤ) :=
  Arm.inverse (bridgeMatrix F (Read.word o α R q t n x a) 0)

theorem tensors (h : Dual s l w v α R q) (hw : PositiveScale l w) (b : Fin F.ends.count) :
    Chart l w v q (cost F) (fun z p => tensor s (RingHom.id ℝ) (dualAt s α z) b p.2.2.2)
      (fun t n x p => tensor s PowerSeries.C (actual o α R q t n x (clock F p)) b p.2.2.2) := by
  obtain ⟨D,hD,hh⟩ := clock_control F ι
  have he (a c : κ) :
      Chart l w v q (cost F (ι := ι)) (fun z _ => dualAt s α z a c)
        (fun t n x p => actual o α R q t n x (clock F p) a c) := by
    have h₀ := transport h hw (fun p : Face ι => (clock F p,a,c))
      ((measurable_clock F ι).prodMk measurable_const) (measurable_cost F ι) measurable_fst hD hh
    simpa only [one_mul,map_one,dualAt,actual] using h₀
  unfold tensor
  refine Chart.sum univ _ _ fun a _ => Chart.constant ?_ hw (F.ends.right a b)
  refine Chart.sum univ _ _ fun c _ => ?_
  let m := fun p : Face ι => s.spread (c,p.2.2.2)
  have hm : Measurable m :=
    (Measurable.of_discrete (f := fun i => s.spread (c,i))).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact (he a c).scale hw m hm (Finset.sum_nonneg (s := univ)
    (f := fun i => |s.spread (c,i)|) fun _ _ => abs_nonneg _)
      fun p => single_le_sum (f := fun i => |s.spread (c,i)|)
        (fun _ _ => abs_nonneg _) (mem_univ p.2.2.2)

theorem tensor_static (α : Wide) :
    ∀ᶠ z in 𝓝 (F.slice o α.width), ∀ (b : Fin F.ends.count) (i : ι),
      tensor s (RingHom.id ℝ) (dualAt s α z) b i =
        (charge s i).form (Flow.value F.cost F.period_pos (F.put o α.width z) α.width) (b,0) := by
  filter_upwards [Flow.Slot.sampled_entry α s.twin rfl] with z hz b i
  rw [charge_form,tensor]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]
  exact congrArg (· * F.ends.right a b) (Finset.sum_congr rfl fun c _ => by
    rw [mul_comm]
    exact congrArg (· * s.spread (c,i)) (hz (a,c)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
