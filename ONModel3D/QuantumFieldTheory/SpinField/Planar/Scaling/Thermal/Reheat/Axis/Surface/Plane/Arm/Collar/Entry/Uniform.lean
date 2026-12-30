module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Event

/-! Finite labels are read from the conditional means of their
indicator functions in the corresponding thermal observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open MeasureTheory Filter Recovery.Separation.Transfer
open Opening (ProjectionTransport)
open Equator.Plane.Bridge (Config)
open StatisticalMechanics.PhaseDiagram
open Equator.Contact.Outer
open Equator.Contact.Outer.Redraw (flag)
open scoped Topology

variable {Ξ E : Type*} {J JU JV : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E]
    {ρ : Measure Ξ} {μ : @Measure E e} {β : ℕ → Length.Band} {π : ℕ → Ξ → Config} {G : Ξ → E}
    {D R DU DV : ℕ → MeasurableSpace Config}

/-- Strong representatives need not already be measurable in the
original-lattice observation. The projection will impose that restriction. -/
def Represented (ρ : Measure Ξ) (β : ℕ → Length.Band) (μ : Measure E)
    (π : ℕ → Ξ → Config) (G : Ξ → E) (J : MeasurableSpace E) : Prop :=
  ∀ ⦃f : E → ℝ⦄, Measurable[J] f → MemLp f 2 μ →
    ∃ Z : ℕ → Config → ℝ, (∀ n, MemLp (Z n) 2 (XY.freeState (β n)).toMeasure) ∧ Square ρ (fun n => Z n ∘ π n) (f ∘ G)

variable [IsFiniteMeasure ρ] [IsFiniteMeasure μ]

/-- Read the labels from their projected indicator scores in the given observation. -/
theorem projected_label (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hU : ProjectionTransport ρ β μ π G DU JU) (hrep : Represented ρ β μ π G JU)
    (a : Redraw.Label JU) (fallback : Fin a.size) :
    ∃ A : ℕ → Config → Fin a.size, (∀ n i, MeasurableSet[DU n] (A n ⁻¹' {i})) ∧
      ∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (a.read (G x))) := by
  have hs (i : Fin a.size) : Measurable[JU] (fun x => flag i (a.read x)) :=
    Measurable.ite (a.measurable_fiber i) measurable_const measurable_const
  have hi (i : Fin a.size) : MemLp (fun x => flag i (a.read x)) 2 μ := by
    refine MemLp.of_bound ((hs i).mono hU.limit le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    unfold flag
    split_ifs <;> norm_num
  choose Y hYn hY using fun i => hrep (hs i) (hi i)
  let p (n : ℕ) (x : Config) (i : Fin a.size) := ((XY.freeState (β n)).toMeasure[Y i n | DU n]) x
  let A (n : ℕ) (x : Config) := Redraw.Score.pick fallback (p n x)
  have hp (n : ℕ) (i : Fin a.size) : Measurable[DU n] (fun x => p n x i) :=
    stronglyMeasurable_condExp.measurable
  have hS (i : Fin a.size) : Square ρ (fun n x => p n (π n x) i)
      (fun x => flag i (a.read (G x))) := by
    have h := hU.project (hi i) (hYn i) (hY i)
    rw [condExp_of_stronglyMeasurable hU.limit (hs i).stronglyMeasurable
      ((hi i).integrable one_le_two)] at h
    exact h
  refine ⟨A,fun n => Redraw.Score.pick_fiber fallback (p n) (hp n),?_⟩
  exact Redraw.Score.pick_square fallback
    (fun n i => ((hp n i).mono (hU.le n) le_rfl).comp (hπ n).measurable) hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
end
