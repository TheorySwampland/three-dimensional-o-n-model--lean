module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.System

/-! The real signed samples have invertible pairing throughout the
retained length window. This uses only convergence of the original
table, with every positive order taken at the very same moving base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
open Asymptotics Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Filter ℕ} {w J : ℕ → ℝ}
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    {p : Family ℕ X (Table.Map F.Tone)}
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
variable (u : Wide)

include B in
theorem gram_limit (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hn : (fun s => w (s+1)) =O[g] w)
    (ho : Tendsto (fun s => origin (p s)) g (𝓝 (F.slice o u.width))) (b : ℕ) :
    Tendsto (fun z : ℕ × ℕ => rawGram F (byPeriod o u z.2
      (Lag.Clock.sample R p z.1 0 0))) (along g w b) (𝓝 (rawGram F V)) := by
  have hs (a : Flow.Family) :
      Tendsto (fun z : ℕ × ℕ => byPeriod o u z.2 (Lag.Clock.sample R p z.1 0 0) a)
        (along g w b) (𝓝 (V a)) := by
    let t := Flow.period F.ratio.val F.period a
    have h := ((word_analytic o u a _).continuousAt.tendsto.comp
      (ho.comp (lag_limit hw hJ hn b F.long t)))
    rw [F.put_slice,B.steady u] at h
    simpa only [byPeriod,sample_origin,Function.comp_def,t] using h
  refine Flow.Cut.tendsto_matrix fun i j => ?_
  simp only [raw_entry,bridgeMatrix,Matrix.of_apply]
  exact tendsto_finsetSum _ fun q _ => tendsto_const_nhds.smul (hs _)

theorem physical (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hn : (fun s => w (s+1)) =O[g] w) (hp : F.Paid N F.bound)
    (ho : Tendsto (fun s => origin (p s)) g (𝓝 (F.slice o u.width))) (b : ℕ) :
    ∀ᶠ s in g, ∀ l < 2 * depth w b s, ∀ n,
      IsUnit (rawGram F (byPeriod o u l (Lag.Clock.sample R p s n 0))) ∧
      ∀ a c, AnalyticAt ℝ (timed B u l a c ∘ Lag.Clock.sample R p s n) 0 := by
  have hh := (gram_limit R B u hw hJ hn ho b).eventually
    (Units.isOpen.mem_nhds (gram_unit B hp))
  filter_upwards [along_iff.mp hh] with s hs l hl n
  have he : Lag.Clock.sample R p s n 0 = Lag.Clock.sample R p s 0 0 := by
    funext t
    rw [sample_origin,sample_origin]
  have hu : IsUnit (rawGram F (byPeriod o u l (Lag.Clock.sample R p s n 0))) := by
    rw [he]
    exact hs _ hl
  exact ⟨hu,timed_analytic B u hp _ l (sample_analytic R p s n) hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
