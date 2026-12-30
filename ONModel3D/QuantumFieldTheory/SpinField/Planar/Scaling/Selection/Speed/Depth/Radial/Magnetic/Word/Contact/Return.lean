module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Renewal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! The analytic inputs of the physical renewal use the actual
uncorrected series. Thus it suffices to verify the insertion and the
letter-coordinate update for their ordinary formal substitutions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u : Flow.Wide} {γ : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {step : Λ → Λ} {data : B.PeriodData}
    {p : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    [Nonempty κ] {U : Family ℕ X (X →L[ℝ] ι → ℝ)}
    {c : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}
    {t : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}

theorem renewal_from_contact (hw : PositiveScale l w) (h₀ : Z 0 = F.slice o u.width)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n) (hraw : ∀ n, origin (p n) = z₀ n)
    (hc : Residue.Observations l D f w h Z read step p v ∧
      Adjacent l w d p ∧ Adjacent l w d v)
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {Q : FormalMultilinearSeries ℝ (X →L[ℝ] X) (Flow.Seq (X →L[ℝ] X))}
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (hQ : HasFPowerSeriesAt (period_power F.long) Q 0)
    (axis : X ≃L[ℝ] (Fin r → ℝ))
    (hU : BoundedCoeff l U) (hU' : BoundedCoeff l (fun n => U (n+1)))
    (ht : Translates l w d U (fun n => U (n+1)))
    (hL : Tendsto (fun n => origin (U n)) l (𝓝 (data.column.comp axis.toContinuousLinearMap)))
    (hupdate : Modulo l w v U (gather_update level_operator_norm update_summable
      (atTable a (F.slice o u.width) p) U (atTable Q 0 (derivative v))))
    (hb : BoundedCoeff l c) (hadj : Adjacent l w d c)
    (he : ∀ᶠ n in l, ∀ j, j = n ∨ j = n+1 →
      z₀ j + origin (c j) (data.project (origin (U j) (d j))) = z j ∧
        data.project.comp (origin (U j)) = ρ j)
    (hflow : HasFPowerSeriesAt (B.flow u.val γ) t (Z 0))
    (hins : let R := outer_response data.project U
      let L := F.widen u.val γ
      Modulo l w v (derivative (Move.read L p) +
        (fixed X L ⋄ (c ⋄ R)) ⋄ derivative v) (atTable t (Z 0) p ⋄ R)) :
    Nonempty (Chain.Scale.Cap.Physical.Renewal data u γ D f h read step Z l w z₀ z ρ d) := by
  obtain ⟨h₁,h₂⟩ := rates_and_powers hw h₀ hz hf hZ hv hc.1 ha hQ
  refine ⟨⟨p,v,U,c,_,_,axis,hc,hv,hbase,hraw,h₁,h₂,hU,hU',ht,hL,hupdate,hb,hadj,?_,
    t,hflow,hins⟩⟩
  filter_upwards [he] with n hn j hj
  rw [hraw]
  exact hn j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
