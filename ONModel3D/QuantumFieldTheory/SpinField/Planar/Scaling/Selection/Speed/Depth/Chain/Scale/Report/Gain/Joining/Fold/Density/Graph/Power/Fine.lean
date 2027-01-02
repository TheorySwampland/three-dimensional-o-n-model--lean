module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gauge.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula

/-! The fine scale uses a single displaced gauge pair. Its static powers agree in one neighborhood and the measured factor is available on the whole signed clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Meet.Resolvent (Sequence)
open Move
open PowerSeries (coeff)
open scoped Classical Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables}

private theorem pair_at {m : ℕ} (hc : ∀ i : Fin 2, F.fee (F.gaugePair m i) ≤ F.bound)
    (o : F.Tables) (Y : Flow.Family → ℝ) (i : Fin 2) :
    Flow.bounded ((F.couples o m).form Y) i = Y (F.gaugePair m i) := by
  rw [Flow.bounded_finite]
  exact (F.scale_read o (F.gaugePair m) .of_discrete (fun _ => 1) measurable_const
    Y i (by rw [abs_one,one_mul]; exact hc i)).trans (one_mul _)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)

local notation "c₀" => F.slice o u.width
local notation "g" => fun z => Read.scalar o u (F.gaugePair N.finer 0) z /
  Read.scalar o u (F.gaugePair N.finer 1) z

theorem fine (hc : ∀ i : Fin 2, F.fee (F.gaugePair N.finer i) ≤ F.bound) :
    ∀ᶠ z in 𝓝 c₀, ∀ j : ℕ,
      (F.climb H.steady N.finer H.fine H.fine').map (F.put o u.width z) (u,j) =
        (F.finer N.finer).val^j * (g z)^(j+1) := by
  have he (Y : Flow.Family → ℝ) :
      Flow.bounded ((F.gauge H.steady N.finer H.fine).form Y) () =
        Y (F.gaugePair N.finer 0) / Y (F.gaugePair N.finer 1) := by
    rw [Flow.bounded_finite,Flow.Frame.gauge]
    erw [Flow.Symbol.through_form]
    exact congrArg₂ (· / ·) (pair_at hc o Y 0) (pair_at hc o Y 1)
  have hn : Read.scalar o u (F.gaugePair N.finer 1) c₀ ≠ 0 := by
    rw [Read.scalar,F.put_slice,H.steady u,← pair_at hc o V 1]
    exact H.fine
  have ha : AnalyticAt ℝ (g) c₀ :=
    (Reconcile.Projection.word_analytic o u (F.gaugePair N.finer 0) c₀).div
      (Reconcile.Projection.word_analytic o u (F.gaugePair N.finer 1) c₀) hn
  have hb : |(F.finer N.finer).val| * ‖g c₀‖ < 1 := by
    simp only [Read.scalar,F.put_slice,H.steady u]
    rw [← he V]
    exact H.fine'
  let S := F.climb H.steady N.finer H.fine H.fine'
  have ht₀ : ∀ᶠ z in 𝓝 c₀, |(F.finer N.finer).val| * ‖g z‖ < 1 :=
    (continuousAt_const.mul ha.continuousAt.norm).eventually (gt_mem_nhds hb)
  filter_upwards [column_formula u S rfl,ht₀] with z hz ht j
  refine (column_apply u S z j).symm.trans ((hz j).trans ?_)
  change Flow.powers (F.finer N.finer).val
    (Flow.bounded ((F.gauge H.steady N.finer H.fine).form
      (Flow.value F.cost F.period_pos (F.put o u.width z) u.width)) ()) j = _
  rw [he]
  exact Flow.powers_apply ht j

variable {v : Family ℕ X X} {d : ℕ → X}

include H in
theorem source (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hm : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l q) (ht : Translates l w d q (fun s => q (s+1)))
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 c₀))
    (hc : ∀ i : Fin 2, F.fee (F.gaugePair N.finer i) ≤ F.bound) :
    Line.Source l w v q (id : ℤ → ℤ) (fun _ => 1) (fun z _ => g z)
      (fun s n x a => Ratio.factor o u R q s n x a N.finer) := by
  have hn : V (F.gaugePair N.finer 1) ≠ 0 := by
    rw [← pair_at hc o V 1]
    exact H.fine
  obtain ⟨D,P,_,hP,hD,_,hread⟩ := Shift.Gauge.single H u N.finer hw hJ hm hf hp ht ho hn
  let Z : Table.Map ℤ := Table.ofBound (fun _ => 1) measurable_const 1 fun _ => by rw [norm_one]
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight Z
  have hl (x : ℝ) (a : ℤ) : L x a = x := mul_one _
  intro ξ hξ
  obtain ⟨A,hA,hmod,ha⟩ := Shift.linear (D := D) hw hξ measurable_id L hD.1 hD.2
  refine ⟨A,_,_,hA,Line.linear ((Shift.weigh measurable_id hξ).comp L) hP,hmod,?_,?_⟩
  · intro z a
    rw [ContinuousLinearMap.comp_apply,Shift.weigh_apply,hl,mul_one]
  intro B
  filter_upwards [hread B] with s hs n i hi x a ht
  refine (ha s i (fun _ => x) a).trans ?_
  rw [hl,mul_one]
  exact congrArg (ξ^a.natAbs * ·) (hs n i hi x a ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
