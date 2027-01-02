module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Tensor

/-! Assemble the complete right endpoint of the insertion from a finite collection of normalized words. The reference table is the actual symbol map in a common neighborhood. -/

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

def assembled (α : Wide) {J : Type} [CommRing J] (C : ℝ →+* J) (Y : Flow.Family → J)
    (G : κ → κ → J) (p : Face ι) :=
  ∑ b : Fin F.ends.count × Bool,
    term o α C Y b.1 b.2 p * tensor s C G b.1 p.2.2.2

theorem assembled_chart (hw : PositiveScale l w) (h : Line.Words l w v o α R q)
    (hu : Dual s l w v α R q) :
    Chart l w v q (cost F)
      (fun z p => assembled s α (RingHom.id ℝ) (fun b => Read.scalar o α b z) (dualAt s α z) p)
      (fun t n x p => assembled s α PowerSeries.C (Read.word o α R q t n x p.1)
        (actual o α R q t n x (clock F p)) p) := by
  unfold assembled
  refine Chart.sum univ _ _ fun b _ => ?_
  exact (measured h hw b.1 b.2).times (tensors s hu hw b.1) hw

theorem assembled_static (α : Wide) :
    ∀ᶠ z in 𝓝 (F.slice o α.width), ∀ p : Face ι,
      assembled s α (RingHom.id ℝ) (fun b => Read.scalar o α b z) (dualAt s α z) p =
        (Time.openedArm (charge s p.2.2.2) rfl).map (F.put o α.width z) (α,place p) := by
  filter_upwards [tensor_static s α,(Flow.Slot.put_limit o α).eventually
    (eventually_all.mpr fun i => (Time.openedArm (charge s i) rfl).eval)] with z hz he p
  let W := fun b => Read.scalar o α b z
  apply mul_right_cancel₀ ((outer F).level_pos α (place p)).ne'
  refine Eq.trans ?_ (he p.2.2.2 α (place p)).symm
  rw [assembled,Finset.sum_mul]
  change _ = ∑ b : Fin F.ends.count × Bool,
    (F.grown (o := o) b.1 b.2).form W (place p) * (charge s p.2.2.2).form W (b.1,0)
  exact Finset.sum_congr rfl fun b _ => by
    rw [mul_right_comm,static_term,hz]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
