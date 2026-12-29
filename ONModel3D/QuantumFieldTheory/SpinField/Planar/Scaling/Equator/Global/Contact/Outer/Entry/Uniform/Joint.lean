module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Indicator

/-! The joint signal of the two true labels feeds the uniform
approximation of the conditional matrix on the original lattice. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Recovery.Separation.Transfer
open Recovery.Plane (ProjectionTransport)
open Redraw (flag)

variable {Ξ E Ω : Type*} {M JU JV : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {μ : @Measure E e} {ν : @Measure Ω m}
    {π : ℕ → Ξ → Ω} {G : Ξ → E} {D R DU DV : ℕ → MeasurableSpace Ω}
    {I J : Type} [DecidableEq I] [DecidableEq J]

private theorem mem_both_of_pullback {Y : Type*} [MeasurableSpace Y] {η : Measure Y}
    {q : Ξ → Y} (hq : MeasurePreserving q ρ η) {a : Y → I} {b : Y → J} (i : I × J)
    (ha : MeasurableSet (a ⁻¹' {i.1})) (hb : MeasurableSet (b ⁻¹' {i.2}))
    (h : MemLp (both a b i ∘ q) 2 ρ) : MemLp (both a b i) 2 η := by
  have h₁ : Measurable (fun x => flag i.1 (a x)) :=
    Measurable.ite ha measurable_const measurable_const
  have h₂ : Measurable (fun x => flag i.2 (b x)) :=
    Measurable.ite hb measurable_const measurable_const
  have hm : Measurable (both a b i) := h₁.mul h₂
  rw [← hq.map_eq, memLp_map_measure_iff hm.aestronglyMeasurable hq.measurable.aemeasurable]
  exact h

variable [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [Nonempty E] [Fintype I] [Fintype J]

/-- Finite local ring labels approximate the conditional matrix of the two true labels. -/
theorem uniform_both (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ ν μ π G D M) (hr : ProjectionTransport ρ ν μ π G R (JU ⊔ JV))
    (hu : ProjectionTransport ρ ν μ π G DU JU) (hv : ProjectionTransport ρ ν μ π G DV JV)
    (hrepU : Represented ρ ν μ π G JU) (hrepV : Represented ρ ν μ π G JV)
    {a : E → I} {b : E → J} {A : ℕ → Ω → I} {B : ℕ → Ω → J}
    (ha : ∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (a (G x))))
    (hb : ∀ j, Square ρ (fun n x => flag j (B n (π n x))) (fun x => flag j (b (G x))))
    (hma : ∀ i, MeasurableSet[e] (a ⁻¹' {i})) (hmb : ∀ j, MeasurableSet[e] (b ⁻¹' {j}))
    (hmA : ∀ n i, MeasurableSet[m] (A n ⁻¹' {i})) (hmB : ∀ n j, MeasurableSet[m] (B n ⁻¹' {j}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k l : ℕ) (g : Fin k × Fin l → I × J → I × J → ℝ)
      (C : ℕ → Ω → Fin k) (L : ℕ → Ω → Fin l),
      (∀ n i, MeasurableSet[DU n] (C n ⁻¹' {i})) ∧
      (∀ n j, MeasurableSet[DV n] (L n ⁻¹' {j})) ∧
      ∀ᶠ n in atTop, (∑ i, ∑ j, ∫ x,
        |reading (D n) (R n) ν (both (A n) (B n) i) (both (A n) (B n) j) x -
          g (C n x,L n x) i j| ∂ν) < ε := by
  have hs (i : I × J) : Square ρ (fun n => both (A n) (B n) i ∘ π n) (both a b i ∘ G) :=
    square_both ha hb i
  have hX (i : I × J) : MemLp (both a b i) 2 μ :=
    mem_both_of_pullback hG i (hma i.1) (hmb i.2) (hs i).fixed
  have hP (i : I × J) (n : ℕ) : MemLp (both (A n) (B n) i) 2 ν :=
    mem_both_of_pullback (hπ n) i (hmA n i.1) (hmB n i.2) ((hs i).varying n)
  obtain ⟨u,v,g,C,L,hC,hL,_,_,h⟩ := uniform hπ hG hd hr hu hv hrepU hrepV hX hP hs hε
  exact ⟨u.size,v.size,g,C,L,hC,hL,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
