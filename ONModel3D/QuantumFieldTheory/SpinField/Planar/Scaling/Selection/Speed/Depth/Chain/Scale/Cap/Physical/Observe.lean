module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Renewal

/-! The two uses of a lattice expansion agree at the original
table. The signed correction is applied after taking that reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant MeasureTheory
open Radial.Magnetic.Word
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u b : Flow.Wide} {γ : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {step : Λ → Λ} {data : B.PeriodData}

variable (g : Renewal data u γ D f h read step Z l w z₀ z ρ d)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0)

include g hz hf hZ

theorem Renewal.raw_limit : Tendsto z₀ l (𝓝 (Z 0)) :=
  ((g.contact.1.finite.first hz hf hZ 0).1).congr' (.of_forall g.actual)

theorem Renewal.change :
    ∃ (c : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone))
      (U : Family ℕ X (X →L[ℝ] ι → ℝ)), BoundedCoeff l c ∧ BoundedCoeff l U ∧
      Tendsto z₀ l (𝓝 (Z 0)) ∧
      ∀ᶠ n in l, z₀ n + origin (c n) (data.project (origin (U n) (d n))) = z n := by
  refine ⟨g.c,g.U,g.correction,g.column,g.raw_limit hz hf hZ,?_⟩
  filter_upwards [g.table] with n hn
  rw [← g.actual]
  exact (hn n (Or.inl rfl)).1

theorem Renewal.observation
    (hw : PositiveScale l w) (hd : d =O[l] w) (h₀ : Z 0 = F.slice o u.width)
    (hub : u.val ≤ b.val) {δ : ℝ} (hδ : 0 ≤ δ) (y : Fin r → F.Tone)
    (e : Chart.Equation (Z 0) (Fin r → ℝ) (Flow.Frame.Solvable.Variables ι r)
      (Flow.Frame.Solvable.Variables ι r))
    (I : Insertion (Measure.count : Measure ℕ) (Z 0)
      (F.widen u.val γ) e.period (B.flow u.val γ) 0)
    (hm : e.map = (B.equationAt b).map) (he : e.base = (B.equationAt b).base)
    (hl : e.last = (B.equationAt b).last)
    (hr : ∀ x, e.rhs x = (B.equationAt b).rhs (F.widen u.val b.val x))
    (hi : ∀ᶠ x in 𝓝 (Z 0), I.full x = B.flow u.val γ x) :
    Nonempty (Radial.Reading (S := Flow.spaces (β := u.val) (β' := γ) F.size
      F.size_nonneg F.measurable_tone hδ y Z) e I D f h read step l w z ρ d) := by
  obtain ⟨t,ht,hins⟩ := g.insertion
  exact reading_of_renewal data hub h₀ hm he hl hr g.axis hw hd g.measured g.initial
    hz hf hZ ht hi g.contact.1 g.contact.2.1 g.contact.2.2 g.rate g.powers g.column
    g.next g.translates g.limit g.update g.correction g.local_change g.table hins

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
