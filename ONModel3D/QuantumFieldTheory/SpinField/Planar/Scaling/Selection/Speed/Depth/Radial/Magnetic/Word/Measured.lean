module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! Assemble a reading from the physical renewal, the uncorrected
response formula and the two comparisons of the magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {β v : Flow.Wide}
    {S : Residue.ReferenceData X (Fin r → ℝ) (Table.Map F.Tone) (Table.Map F.Tone)
      (fun _ => Table.Map F.Tone)}
    {e : Chart.Equation (S.Z 0) (Fin r → ℝ) (Flow.Frame.Solvable.Variables ι r)
      (Flow.Frame.Solvable.Variables ι r)}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {p : Family ℕ X (Table.Map F.Tone)}
    {u : Family ℕ X X} {U : Family ℕ X (X →L[ℝ] ι → ℝ)}
    {a : Family ℕ X (Table.Map (ℕ × (ι × ι)))} {Q : Family ℕ X (Flow.Seq (X →L[ℝ] X))}
    {τ : Type} [Fintype τ] [DecidableEq τ] {b : Basis τ ℝ X} {f : τ → MvPowerSeries τ ℂ}
    {H Λ : Type*} [NormedAddCommGroup H] {h : X → H} {read : Λ → X} {step : Λ → Λ}
    {A : Table.Map F.Tone → (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {I : Insertion (Measure.count : Measure ℕ) (S.Z 0) S.L e.period A 0}
    {t : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}
    {c : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone} {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)}

theorem reading_of_renewal
    (data : s.PeriodData) (hβ : β.val ≤ v.val) (hz : S.Z 0 = F.slice o β.width)
    (hmap : e.map = (s.equationAt v).map) (hbase : e.base = (s.equationAt v).base)
    (hlast : e.last = (s.equationAt v).last)
    (hrhs : ∀ x, e.rhs x = (s.equationAt v).rhs (F.widen β.val v.val x))
    (D : X ≃L[ℝ] (Fin r → ℝ)) (hw : PositiveScale l w) (hd : d =O[l] w)
    (hu : BoundedCoeff l u) (h₀ : ∀ n, origin (u n) = d n)
    (hzero : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hflat : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hA : HasFPowerSeriesAt A t (S.Z 0)) (hI : I.full =ᶠ[𝓝 (S.Z 0)] A)
    (hp : Residue.Observations l b f w h S.Z read step p u)
    (hs : Adjacent l w d p) (hs' : Adjacent l w d u)
    (ha : Evaluates l w p (s.rates β) a)
    (hQ : Evaluates l w (derivative u) (period_power F.long) Q)
    (hU : BoundedCoeff l U) (hU' : BoundedCoeff l (fun n => U (n+1)))
    (ht : Translates l w d U (fun n => U (n+1)))
    (hU₀ : Tendsto (fun n => origin (U n)) l (𝓝 (data.column.comp D.toContinuousLinearMap)))
    (hr : Modulo l w u U (gather_update level_operator_norm update_summable a U Q))
    (hc : BoundedCoeff l c) (hc' : Adjacent l w d c)
    (he : ∀ᶠ n in l, ∀ j, j = n ∨ j = n+1 →
      origin (p j) + origin (c j) (data.project (origin (U j) (d j))) = z j ∧
        data.project.comp (origin (U j)) = ρ j)
    (hins : let R := outer_response data.project U
      Modulo l w u (derivative (Move.read S.L p) +
        (fixed X S.L ⋄ (c ⋄ R)) ⋄ derivative u) (atTable t (S.Z 0) p ⋄ R)) :
    Nonempty (Reading (S := S) e I b f h read step l w z ρ d) := by
  have ho := (hp.finite.first hzero hflat hZ 0).1
  have h₁ : Tendsto (fun n => origin (derivative u n)) l (𝓝 0) := by
    apply Series.operator_limit
    intro x
    simp only [derivative,origin_deriv,_root_.zero_apply]
    exact hp.drift.flat hzero hflat x 1 le_rfl
  obtain ⟨hi,hR,hR',htr,⟨hper⟩⟩ := frame_sample data hβ hz hmap hbase hlast hrhs
    D hw hd hu h₀ h₁ hp.bounded ho ha hQ hU hU' ht hU₀ hr
  refine reading_of_correction hA hI hw hd hu h₀ ho hp hs hs' hR hR' htr hi hc hc' ?_ hper hins
  filter_upwards [he] with n hn j hj
  rw [outer_origin]
  exact hn j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
