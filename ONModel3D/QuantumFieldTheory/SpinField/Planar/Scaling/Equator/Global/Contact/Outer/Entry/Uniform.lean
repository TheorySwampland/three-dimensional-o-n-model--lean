module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Uniform.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Score
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Approximation

/-! Use projections of the limiting label indicators to read the finite
labels in the original-lattice records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Filter Recovery.Separation.Transfer
open Recovery.Plane (ProjectionTransport)
open Redraw (flag)
open scoped Topology

variable {Ξ E Ω : Type*} {J JU JV : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {μ : @Measure E e} {ν : Measure Ω} {π : ℕ → Ξ → Ω} {G : Ξ → E}
    {D R DU DV : ℕ → MeasurableSpace Ω}

/-- Strong representatives need not already be measurable in the
original-lattice observation. The projection will impose that restriction. -/
def Represented (ρ : Measure Ξ) (ν : Measure Ω) (μ : Measure E)
    (π : ℕ → Ξ → Ω) (G : Ξ → E) (J : MeasurableSpace E) : Prop :=
  ∀ ⦃f : E → ℝ⦄, Measurable[J] f → MemLp f 2 μ →
    ∃ Z : ℕ → Ω → ℝ, (∀ n, MemLp (Z n) 2 ν) ∧ Square ρ (fun n => Z n ∘ π n) (f ∘ G)

variable [IsFiniteMeasure ρ] [IsFiniteMeasure μ]

/-- Read the labels from their projected indicator scores in the given observation. -/
theorem projected_label (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hU : ProjectionTransport ρ ν μ π G DU JU) (hrep : Represented ρ ν μ π G JU)
    (a : Redraw.Label JU) (fallback : Fin a.size) :
    ∃ A : ℕ → Ω → Fin a.size, (∀ n i, MeasurableSet[DU n] (A n ⁻¹' {i})) ∧
      ∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (a.read (G x))) := by
  have hs (i : Fin a.size) : Measurable[JU] (fun x => flag i (a.read x)) :=
    Measurable.ite (a.measurable_fiber i) measurable_const measurable_const
  have hi (i : Fin a.size) : MemLp (fun x => flag i (a.read x)) 2 μ := by
    refine MemLp.of_bound ((hs i).mono hU.limit le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    unfold flag
    split_ifs <;> norm_num
  choose Y hYn hY using fun i => hrep (hs i) (hi i)
  let p (n : ℕ) (x : Ω) (i : Fin a.size) := (ν[Y i n | DU n]) x
  let A (n : ℕ) (x : Ω) := Redraw.Score.pick fallback (p n x)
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

variable {I : Type*} [Fintype I] {X : I → E → ℝ} {P : I → ℕ → Ω → ℝ}

/-- Choose a single pair of finite labels for the original-lattice
entries, with each label measurable in its own record. -/
theorem uniform [Nonempty E] (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ ν μ π G D J) (hr : ProjectionTransport ρ ν μ π G R (JU ⊔ JV))
    (hu : ProjectionTransport ρ ν μ π G DU JU) (hv : ProjectionTransport ρ ν μ π G DV JV)
    (hrepU : Represented ρ ν μ π G JU) (hrepV : Represented ρ ν μ π G JV)
    (hX : ∀ i, MemLp (X i) 2 μ) (hP : ∀ i n, MemLp (P i n) 2 ν)
    (hx : ∀ i, Square ρ (fun n => P i n ∘ π n) (X i ∘ G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Redraw.Label JU) (b : Redraw.Label JV) (g : Fin a.size × Fin b.size → I → I → ℝ)
      (A : ℕ → Ω → Fin a.size) (B : ℕ → Ω → Fin b.size),
      (∀ n i, MeasurableSet[DU n] (A n ⁻¹' {i})) ∧
      (∀ n j, MeasurableSet[DV n] (B n ⁻¹' {j})) ∧
      (∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (a.read (G x)))) ∧
      (∀ j, Square ρ (fun n x => flag j (B n (π n x))) (fun x => flag j (b.read (G x)))) ∧
      ∀ᶠ n in atTop, (∑ i, ∑ j, ∫ x,
        |reading (D n) (R n) ν (P i n) (P j n) x - g (A n x,B n x) i j| ∂ν) < ε := by
  obtain ⟨a,b,g,hg⟩ := uniform_labels hπ hG hd hr hX hP hx hε
  obtain ⟨A,hA,ha⟩ := projected_label hπ hu hrepU a (a.read Classical.ofNonempty)
  obtain ⟨B,hB,hb⟩ := projected_label hπ hv hrepV b (b.read Classical.ofNonempty)
  exact ⟨a,b,g,A,B,hA,hB,ha,hb,hg A B (fun n i => hu.le n _ (hA n i))
    (fun n j => hv.le n _ (hB n j)) ha hb⟩

omit [IsFiniteMeasure ρ] in
open Critical in
/-- The unrestricted strong representatives are available on the
original realization of the scaling limit. -/
theorem represented_of_realization [IsProbabilityMeasure ρ]
    {η : ProbabilityMeasure (SpinConfiguration 2)} {μ₀ : FieldLaw 2}
    {π₀ : ℕ → Ξ → SpinConfiguration 2} {G₀ : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hS : IsRawField S) (hl : Tendsto (fun n => law η S z (a n)) atTop (𝓝 μ₀))
    (r : Recovery.Plane.Realization ρ η.toMeasure μ₀ π₀ G₀ (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (J₀ : MeasurableSpace (Field 2)) :
    @Represented Ξ (Field 2) (SpinConfiguration 2) _ (instMeasurableSpaceField 2) _
      ρ η.toMeasure (@ProbabilityMeasure.toMeasure _ (instMeasurableSpaceField 2) μ₀) π₀ G₀ J₀ := by
  let _ := instMeasurableSpaceField 2
  intro _ _ hX
  obtain ⟨Z,hZ,h⟩ := Recovery.Separation.Boundary.Approximation.exists_sequence hS hl
    (fun n => (r.mesh n).measurable) (fun n => (r.mesh n).map_eq) r.field.measurable r.field.map_eq r.limit hX
  exact ⟨Z,hZ,⟨hX.comp_measurePreserving r.field,
    fun n => (hZ n).comp_measurePreserving (r.mesh n),h⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
