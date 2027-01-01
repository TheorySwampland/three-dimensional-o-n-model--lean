module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Corrected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.MeasuredLag

@[expose] public section
noncomputable section

/-! The moving field uses the actual inserted layers before
subtracting the signed integer correction. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

open Network.Flow (Family Tuning)
open Real (exp)
open scoped Ring

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {r : ℕ} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ}
    {α β γ : Wide} {θ δ : ℝ} {s : F.Solvable ι N r o V}

def compensation (s : F.Solvable ι N r o V) (h : Margin F δ)
    (ha : α.val + δ * Tree.scope F < β.val) (θ : ℝ) (v : Table.Map F.Tone) :=
  collect θ (phaseEntry F.Tone r (discount F δ)) (indexed s h ha v)

def moving (s : F.Solvable ι N r o V) (h : Margin F δ)
    (ha : α.val + δ * Tree.scope F < β.val) (θ : ℝ) (γ : Wide)
    (v : Table.Map F.Tone) : (Fin r → ℝ) →L[ℝ] Table.Map F.Tone :=
  let x := F.widen α.val β.val v
  total_field θ (F.widen β.val γ.val) (phaseEntry F.Tone r (discount F δ))
    (indexed s h ha v) ((s.equationAt β).period x) (s.flow β.val γ.val x)

theorem moving_rows (data : s.PeriodData) (h : Margin F δ)
    (ha : α.val + δ * Tree.scope F < β.val) (hv : β.val < γ.val)
    (ht : θ ∈ Set.Ioo (discount F δ) 1) :
    PeriodRows θ (F.slice o α.width) (F.widen β.val γ.val) Table.eval
      ((s.equationAt β).period ∘ F.widen α.val β.val)
      (s.flow β.val γ.val ∘ F.widen α.val β.val) (moving s h ha θ γ) (compensation s h ha θ) :=
  (period_layers s h ha).physical_rows data hv ht.1 ht.2

theorem moving_analytic (data : s.PeriodData) (h : Margin F δ)
    (ha : α.val + δ * Tree.scope F < β.val) (hv : β.val < γ.val)
    (ht : θ ∈ Set.Ioo (discount F δ) 1) :
    AnalyticAt ℝ (moving s h ha θ γ) (F.slice o α.width) := by
  have he := F.slice_widen s.steady α β (period_layers s h ha).room.le
  have hp := (F.widen α.val β.val).analyticAt (F.slice o α.width)
  exact (moving_rows data h ha hv ht).analytic_full
    ((s.equationAt β).period_analytic.comp_of_eq hp he)
    ((congrArg (s.equationAt β).period he).trans (data.period_zero β))
    ((Flow.Joint.Arc.flow_analytic s (η := β) (β := γ) hv).comp_of_eq hp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Read the actual movement using a Taylor series of the field
determined by the integer layers, with no freely chosen corrector. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u : Flow.Wide} {γ : Flow.Wide}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {σ : Λ → Λ} {data : B.PeriodData}
    {p : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    [Nonempty κ]
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {axis : X ≃L[ℝ] (Fin r → ℝ)}

open Fold

variable {α : Flow.Wide} {q : Family ℕ X (Table.Map F.Tone)}
    {θ δ : ℝ}

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6144 in
theorem renewal_of_windows
    (hδ : Time.Margin F δ) (hu : α.val + δ * Tree.scope F < u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) (hγ : u.val < γ.val)
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (h₀ : Z 0 = F.slice o u.width)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n) (hraw : ∀ n, origin (p n) = z₀ n)
    (hc : Residue.Observations l D f w h Z read σ p v ∧
      Adjacent l w d p ∧ Adjacent l w d v)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (hlag : FiniteLags l w F.long d v (atTable a (F.slice o u.width) p) U)
    (hL : Tendsto (fun n => origin (U 0 n)) l
      (𝓝 (data.column.comp axis.toContinuousLinearMap)))
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) p q)
    (hi : ∀ t, HasFPowerSeriesAt (Time.moving B hδ hu θ γ) t (F.slice o α.width) →
      Modulo l w v (derivative (Move.read (F.widen u.val γ.val) p))
        (atTable t (F.slice o α.width) q ⋄ outer_response data.project (U 0))) :
    let C := corrector θ ((B.equationAt u).period ∘ F.widen α.val u.val)
      (Time.compensation B hδ hu θ)
    let ρ := fun j => data.project.comp (origin (U 0 j))
    let z := fun j => z₀ j + C (origin (q j)) (ρ j (d j))
    Nonempty (Chain.Scale.Cap.Physical.Renewal data u γ.val D f h read σ Z l w z₀ z ρ d) := by
  obtain ⟨t,hT⟩ := Time.moving_analytic data hδ hu hγ ht
  have he := Evaluates.field hT hq.bounded hq.limit hw.zero
  exact renewal_of_lags hγ hw hd h₀ hz hf hZ hv hbase hraw hc ha
    (hlag.full hw F.long_pos (hd.trans_tendsto hw.zero) hv) hL hq
    (Time.moving_rows data hδ hu hγ ht) he (hi t hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

end
