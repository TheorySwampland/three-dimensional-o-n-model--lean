module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Uniform.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Uniform.Joint

/-! Use a finite label on each thermal ring to represent the joint signal
after exterior prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry

open MeasureTheory Filter Recovery.Separation.Transfer
open StatisticalMechanics.PhaseDiagram
open Opening (ProjectionTransport)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer
open Equator.Contact.Outer.Redraw (flag)
open Surface.Plane.Arm.Collar.Entry (Represented projected_label)
open Equator.Contact.Outer.Entry (reading both square_both mem_both_of_pullback)

variable {Ξ E : Type*} {M JU JV : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E]
    {ρ : Measure Ξ} {μ : @Measure E e} {β : ℕ → Length.Band} {π : ℕ → Ξ → Config} {G : Ξ → E}
    {D R DU DV : ℕ → MeasurableSpace Config}
    {I J : Type} [DecidableEq I] [DecidableEq J]
    [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [Nonempty E] [Fintype I] [Fintype J]

theorem uniform_both (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ β μ π G D M) (hr : ProjectionTransport ρ β μ π G R (JU ⊔ JV))
    (hu : ProjectionTransport ρ β μ π G DU JU) (hv : ProjectionTransport ρ β μ π G DV JV)
    (hrepU : Represented ρ β μ π G JU) (hrepV : Represented ρ β μ π G JV)
    {a : E → I} {b : E → J} {A : ℕ → Config → I} {B : ℕ → Config → J}
    (ha : ∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (a (G x))))
    (hb : ∀ j, Square ρ (fun n x => flag j (B n (π n x))) (fun x => flag j (b (G x))))
    (hma : ∀ i, MeasurableSet[e] (a ⁻¹' {i})) (hmb : ∀ j, MeasurableSet[e] (b ⁻¹' {j}))
    (hmA : ∀ n i, MeasurableSet (A n ⁻¹' {i})) (hmB : ∀ n j, MeasurableSet (B n ⁻¹' {j}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k l : ℕ) (g : Fin k × Fin l → I × J → I × J → ℝ)
      (C : ℕ → Config → Fin k) (L : ℕ → Config → Fin l),
      (∀ n i, MeasurableSet[DU n] (C n ⁻¹' {i})) ∧
      (∀ n j, MeasurableSet[DV n] (L n ⁻¹' {j})) ∧
      ∀ᶠ n in atTop, (∑ i, ∑ j, ∫ x,
        |reading (D n) (R n) (XY.freeState (β n)).toMeasure (both (A n) (B n) i) (both (A n) (B n) j) x -
          g (C n x,L n x) i j| ∂(XY.freeState (β n)).toMeasure) < ε := by
  have hs (i : I × J) : Square ρ (fun n => both (A n) (B n) i ∘ π n) (both a b i ∘ G) :=
    square_both ha hb i
  have hX (i : I × J) : MemLp (both a b i) 2 μ :=
    mem_both_of_pullback hG i (hma i.1) (hmb i.2) (hs i).fixed
  have hP (i : I × J) (n : ℕ) : MemLp (both (A n) (B n) i) 2 (XY.freeState (β n)).toMeasure :=
    mem_both_of_pullback (hπ n) i (hmA n i.1) (hmB n i.2) ((hs i).varying n)
  obtain ⟨u,v,g,hg⟩ := uniform_labels hπ hG hd hr hX hP hs hε
  obtain ⟨C,hC,hc⟩ := projected_label hπ hu hrepU u (u.read Classical.ofNonempty)
  obtain ⟨L,hL,hl⟩ := projected_label hπ hv hrepV v (v.read Classical.ofNonempty)
  exact ⟨u.size,v.size,g,C,L,hC,hL,hg C L (fun n i => hu.le n _ (hC n i))
    (fun n j => hv.le n _ (hL n j)) hc hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry
end
