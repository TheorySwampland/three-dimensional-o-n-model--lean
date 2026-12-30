module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Convergence of the predictor on a coupling of the varying lattice
laws with their common continuum limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union

open Planar.Recovery
open Recovery.Block (Generates Contains Inside)
open Critical Filter MeasureTheory QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_le)
open Recovery.Block.Union (interleave information_le)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ℕ → ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {I : Type} [Finite I] {A : ℕ → I → Set Site} {D : I → Set (Point 2)}
    {b : I → ℕ → Cut} {Y : Field 2 → ℝ}

theorem projection (hS : IsRawField S)
    (h : Tendsto (fun n => law (ν n) S (fun _ => z n) (a n)) atTop (𝓝 μ))
    (hb : ∀ i, Generates (D i) μ (b i))
    (hc : Contains (⋃ i, D i) a (fun n => ⋃ i, A n i))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = (ν n).toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S (fun _ => z n) (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hY : Continuous Y) (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) (hu : Error ν S z a A b Y) :
    Tendsto (fun n => ∫ ξ, (((ν n).toMeasure[Y ∘ field S (fun _ => z n) (a n) |
      ⨆ i, Cell.information (A n i)]) (π n ξ) -
        (μ.toMeasure[Y | info (⋃ i, D i)]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  obtain ⟨c,hc',he⟩ := interleave hb
  let L (n : ℕ) := field S (fun _ => z n) (a n)
  let T (n : ℕ) := (ν n).toMeasure[Y ∘ L n | ⨆ i, Cell.information (A n i)]
  let P := μ.toMeasure[Y | info (⋃ i, D i)]
  have hL (n) : Measurable (L n) := (lattice_scaled hS (fun _ => z n) (a n)).1
  have mt (n) : Measurable (T n) :=
    stronglyMeasurable_condExp.measurable.mono (information_le (A n)) le_rfl
  have hT (n) : MemLp (T n) 2 (ν n).toMeasure := by
    have hx : MemLp (Y ∘ L n) 2 (ν n).toMeasure :=
      MemLp.of_bound (hY.measurable.comp (hL n)).aestronglyMeasurable 1 (.of_forall fun σ =>
        (Real.norm_of_nonneg (hy (L n σ)).1).trans_le (hy (L n σ)).2)
    exact hx.condExp one_le_two
  have mp : Measurable P :=
    stronglyMeasurable_condExp.measurable.mono (info_le _) le_rfl
  have hY' : MemLp Y 2 μ.toMeasure :=
    MemLp.of_bound hY.measurable.aestronglyMeasurable 1 (.of_forall fun ω =>
      (Real.norm_of_nonneg (hy ω).1).trans_le (hy ω).2)
  have hP : MemLp P 2 μ.toMeasure := hY'.condExp one_le_two
  have hv : Tendsto (fun j => ∫ ω, (Strong.Record.mean μ c j Y (Cell.read c j ω) - P ω)^2
      ∂μ.toMeasure) atTop (𝓝 0) := by
    refine (Strong.Record.tendsto μ c hY.measurable hy).congr fun j => integral_congr_ae ?_
    filter_upwards [Recovery.Block.Magnetic.conditional hc' (hY'.integrable one_le_two)] with ω hω
    exact congrArg (fun p => (Strong.Record.mean μ c j Y (Cell.read c j ω) - p)^2) hω.symm
  refine Recovery.Block.Union.Coupling.transfer (F := fun n => L n ∘ π n) (Z := fun n => T n ∘ π n)
    (P := P) (u := fun j => Strong.Record.mean μ c j Y) (fun n => (hL n).comp (hp n))
    hG hg hc' ht (fun n => (mt n).comp (hp n)) ?_ mp hP.integrable_sq hv ?_
  · intro n
    have hT' : MemLp (T n) 2 (ρ.map (π n)) := by
      rw [hl n]
      exact hT n
    exact (hT'.comp_of_map (hp n).aemeasurable).integrable_sq
  intro ε hε
  filter_upwards [hu.estimate hS h hc' he hc hY hy hε] with j hj
  filter_upwards [hj] with n hn
  let U (σ : Ω) := (T n σ - Strong.Record.mean μ c j Y (Cell.read c j (L n σ)))^2
  have hm : Measurable U :=
    ((mt n).sub (Strong.Coupling.row_measurable c j
      (Strong.Record.mean μ c j Y) (hL n))).pow_const 2
  have eq := integral_map (μ := ρ) (hp n).aemeasurable hm.aestronglyMeasurable
  rw [hl n] at eq
  exact eq.symm.trans_lt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union
