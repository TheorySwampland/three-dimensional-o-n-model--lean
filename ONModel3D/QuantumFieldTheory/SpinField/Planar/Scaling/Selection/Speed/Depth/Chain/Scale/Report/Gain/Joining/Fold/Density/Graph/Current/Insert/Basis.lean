module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Expression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Word

/-! Pull the measured source through each of the three actual diagram maps. The original cost of the disconnected term is the product of both costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Hulled)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q] {F : Frame κ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {q : Family ℕ X (Table.Map F.Tone)} {d : P → ℝ}
    {K H : Table.Map F.Tone → P → ℝ} {T U : ℕ → ℕ → X → P → Direction}
open Meet.Resolvent (Sequence)

variable {ι : Type} [MeasurableSpace ι] {o : F.Tables} {α : Wide}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

theorem diagram (h : Line.Words l w v o α R q) (hw : PositiveScale l w)
    {g : Face ι → Flow.Family} (hg : Measurable g)
    (ht : Controlled F (fun p => Shift.stamp F (p.1,g p))) :
    Chart l w v q (cost F) (fun z p => read F α (RingHom.id ℝ)
      (fun b => Read.scalar o α b z) (g p)) (fun t n x p =>
        read F α PowerSeries.C (Read.word o α R q t n x p.1) (g p)) := by
  obtain ⟨D,hD,hd⟩ := ht
  unfold Line.Words at h
  have h₀ := transport h hw (fun p : Face ι => (p.1,g p)) (measurable_fst.prodMk hg)
    (measurable_cost F ι) (Shift.measurable_stamp F) hD hd
  simpa only [read,RingHom.id_apply] using h₀

theorem measured (h : Line.Words l w v o α R q) (hw : PositiveScale l w)
    (b : Fin F.ends.count) (d : Bool) :
    Chart l w v q (cost F (ι := ι)) (fun z p => term o α (RingHom.id ℝ)
      (fun b => Read.scalar o α b z) b d p)
      (fun t n x p => term o α PowerSeries.C (Read.word o α R q t n x p.1) b d p) := by
  have hp : Measurable (fun p : Face ι => p.2.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hi : Measurable (inside F b (ι := ι)) := (F.measurable_limb b).comp (measurable_place ι)
  have ha : Measurable (attached F b (ι := ι)) := Flow.measurable_join.comp (hp.prodMk hi)
  obtain ⟨h₁,h₂,h₃⟩ := delays F b ι
  have he : Chart l w v q (cost F (ι := ι)) (fun z p => separated α (RingHom.id ℝ)
      (fun b => Read.scalar o α b z) b d p)
      (fun t n x p => separated α PowerSeries.C (Read.word o α R q t n x p.1) b d p) := by
    cases d
    · exact (diagram h hw hp h₁).times (diagram h hw hi h₂) hw
    exact diagram h hw ha h₃
  exact he.scale hw (fun p => measure F o α b d (place p))
    ((measurable_measure F o α b d).comp (measurable_place ι))
    F.bound_nonneg (fun p => measure_bound F o α b d (place p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
