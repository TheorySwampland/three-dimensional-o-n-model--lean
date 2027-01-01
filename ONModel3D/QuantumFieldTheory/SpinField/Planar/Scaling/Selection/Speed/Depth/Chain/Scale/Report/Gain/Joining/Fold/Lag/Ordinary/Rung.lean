module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Real
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Evaluate the complete arm and its dual at the lower endpoint. A single neighborhood controls every length and every measured inner table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open Meet.Resolvent (Sequence)
open scoped Topology Ring

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    {p : Family ℕ X (Table.Map F.Tone)}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {U : ℕ → Family ℕ X (X →L[ℝ] (ι → ℝ))}

open scoped ENNReal

theorem all_at (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width)) :
    ∀ᶠ z in 𝓝 (F.slice o u.width), ∀ T : FormalMultilinearSeries ℝ X (Table.Map F.Tone),
      origin T = z → ∀ n m, n ≤ m → ∀ j b c x,
       jetValue (armAt B u j b c ∘ T.partialSum (m+1)) n x =
        armRead j b c (substitute a (F.slice o u.width) T n (fun _ => x)) := by
  obtain ⟨ρ,hρ⟩ := ha
  filter_upwards [Metric.eball_mem_nhds _ hρ.r_pos,
    eventually_eventually_nhds.mpr (actual_arm B u hp)] with z hz hh T hT n m hn j b c x
  subst z
  have he : (‖origin T - F.slice o u.width‖₊ : ℝ≥0∞) < ρ := by
    simpa [eDist_eq_eNorm_sub] using! hz
  have ht := (armRead j b c).comp_hasFPowerSeriesOnBall (hρ.changeOrigin he)
  rw [add_sub_cancel] at ht
  have hs : HasFPowerSeriesAt (armAt B u j b c)
      (armSeries (o := o) u a (origin T) j b c) (origin T) :=
    ht.hasFPowerSeriesAt.congr (hh.mono fun x hx => hx j b c)
  rw [polynomial_at T hs hn,armSeries,linear_compose]
  rfl

theorem rung (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width))) :
    ∀ᶠ s in l, ∀ i : ℕ, (i:ℝ) ≤ Meet.Weight.threshold w J s → ∀ n m, n ≤ m → ∀ j b c x,
      jetValue (armAt B u j b c ∘ (action R p i s).partialSum (m+1)) n x =
        (1/2:ℝ)^j * ((1/2:ℝ)^j *
          lagCut w J (action R (atTable a (F.slice o u.width) p)) i s n (fun _ => x) (j,b,c)) := by
  filter_upwards [past_limit (R := R) hw hJ ho (all_at (X := X) B u hp ha)]
    with s hs i hi n m hn j b c x
  rw [hs i hi (action R p i s) rfl n m hn j b c x,lagCut,ite_eq_left hi,action_atTable]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
