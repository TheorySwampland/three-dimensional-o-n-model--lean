module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Outer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! A single lattice expansion controls both identification of the
magnetic law and the period-corrected reading used for selection. -/

@[expose] public section
noncomputable section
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

/-- Lattice expansions on a single visiting sequence before changing
the magnetic table by the signed derivative of the displacement. -/
structure Renewal (data : B.PeriodData) (u : Flow.Wide) (γ : ℝ)
    (D : Basis (Fin r) ℝ X) (f : Fin r → MvPowerSeries (Fin r) ℂ) (h : X → H)
    (read : Λ → X) (step : Λ → Λ) (Z : X → Table.Map F.Tone)
    (l : Filter ℕ) (w : ℕ → ℝ) (z₀ z : ℕ → Table.Map F.Tone)
    (ρ : ℕ → X →L[ℝ] (Fin r → ℝ)) (d : ℕ → X) where
  raw : Family ℕ X (Table.Map F.Tone)
  shift : Family ℕ X X
  U : Family ℕ X (X →L[ℝ] ι → ℝ)
  c : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)
  rates : Family ℕ X (Table.Map (ℕ × (ι × ι)))
  power : Family ℕ X (Flow.Seq (X →L[ℝ] X))
  axis : X ≃L[ℝ] (Fin r → ℝ)
  contact : Residue.Observations l D f w h Z read step raw shift ∧
    Adjacent l w d raw ∧ Adjacent l w d shift
  measured : BoundedCoeff l shift
  initial : ∀ n, origin (shift n) = d n
  actual : ∀ n, origin (raw n) = z₀ n
  rate : Evaluates l w raw (B.rates u) rates
  powers : Evaluates l w (derivative shift) (period_power F.long) power
  column : BoundedCoeff l U
  next : BoundedCoeff l (fun n => U (n+1))
  translates : Translates l w d U (fun n => U (n+1))
  limit : Tendsto (fun n => origin (U n)) l (𝓝 (data.column.comp axis.toContinuousLinearMap))
  update : Modulo l w shift U
    (gather_update level_operator_norm update_summable rates U power)
  correction : BoundedCoeff l c
  local_change : Adjacent l w d c
  table : ∀ᶠ n in l, ∀ j, j = n ∨ j = n+1 →
    origin (raw j) + origin (c j) (data.project (origin (U j) (d j))) = z j ∧
      data.project.comp (origin (U j)) = ρ j
  insertion : ∃ t, HasFPowerSeriesAt (B.flow u.val γ) t (Z 0) ∧
    let R := outer_response data.project U
    let L := F.widen u.val γ
    Modulo l w shift (derivative (Move.read L raw) +
      (fixed X L ⋄ (c ⋄ R)) ⋄ derivative shift) (atTable t (Z 0) raw ⋄ R)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
