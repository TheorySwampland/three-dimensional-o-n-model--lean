module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Coordinate labels from complementary slices of a finite product chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory MeasurableSpace ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart combine combine_left combine_right)
open scoped Classical

variable {ι C X : Type*} [Fintype ι] [MeasurableSpace C] [MeasurableSpace X]
    (q : Chart ι C X)

private def back (I : Set ι) (a : I → X) : ↥(Iᶜᶜ) → X :=
  fun i => a ⟨i,by simpa only [compl_compl] using i.property⟩

private theorem back_preserving (I : Set ι) (c : C) :
    MeasurePreserving (back (X := X) I) (q.rows I c) (q.rows Iᶜᶜ c) := by
  have h (J : Set ι) (he : J = I) : MeasurePreserving
      (fun a : I → X => fun j : J => a ⟨j,he ▸ j.property⟩) (q.rows I c) (q.rows J c) := by
    subst J
    exact MeasurePreserving.id _
  exact h _ (compl_compl I)

omit [Fintype ι] [MeasurableSpace X] in
private theorem swap (I : Set ι) (a : I → X) (b : ↥(Iᶜ) → X) :
    combine I a b = combine Iᶜ b (back I a) := by
  funext i
  by_cases hi : i ∈ I
  · exact (combine_left I a b ⟨i,hi⟩).trans
      (combine_right Iᶜ b (back I a) ⟨i,by simpa only [compl_compl] using hi⟩).symm
  · exact (combine_right I a b ⟨i,hi⟩).trans
      (combine_left Iᶜ b (back I a) ⟨i,hi⟩).symm

omit [Fintype ι] in
theorem measurable_combine (I : Set ι) :
    Measurable (fun p : (I → X) × (↥(Iᶜ) → X) => combine I p.1 p.2) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∈ I)).symm.measurable

variable [StandardBorelSpace X]

/-- The slot label uses only its own coordinate and the common exterior. -/
def label (i : ι) (c : C) (x : X) : ℕ :=
  let I : Set ι := {i}
  Majority.tag (q.rows Iᶜ c) {b | (c,combine I (fun _ => x) b) ∈ q.event}

theorem measurable_label (i : ι) : Measurable (fun p : C × X => label q i p.1 p.2) := by
  let I : Set ι := {i}
  let S : Set ((C × X) × (↥(Iᶜ) → X)) :=
    {p | (p.1.1,combine I (fun _ => p.1.2) p.2) ∈ q.event}
  have hs : MeasurableSet S :=
    q.measurable.preimage (measurable_fst.fst.prodMk ((measurable_combine I).comp
      ((Measurable.of_eval fun _ => measurable_fst.snd).prodMk measurable_snd)))
  exact Majority.measurable_tag ((q.rows Iᶜ).comap Prod.fst measurable_fst) hs

/-- The column read by the other three holes determines a single slot label. -/
theorem label_fiber (i : ι) (hs : q.Slices ({i} : Set ι)ᶜ)
    (hp : q.Positive ({i} : Set ι)ᶜ) (hu : q.Positive {i}) :
    ∀ᵐ c ∂q.base, ∀ᵐ b ∂q.rows ({i} : Set ι)ᶜ c, ∃ n : ℕ, ∀ᵐ a ∂q.rows {i} c,
      (c,combine {i} a b) ∈ q.event ↔ label q i c (a ⟨i,by simp⟩) = n := by
  let I : Set ι := {i}
  filter_upwards [hs,hp,hu] with c h₁ h₂ h₃
  let S : Set ((I → X) × (↥(Iᶜ) → X)) := {p | (c,combine I p.1 p.2) ∈ q.event}
  have hm : MeasurableSet S :=
    q.measurable.preimage (measurable_const.prodMk (measurable_combine I))
  have he (a : I → X) : Prod.mk a ⁻¹' S = q.slice Iᶜ c (back I a) := by
    ext b
    change (c,combine I a b) ∈ q.event ↔ (c,combine Iᶜ b (back I a)) ∈ q.event
    rw [swap]
  have hrow : ∀ᵐ a ∂q.rows I c, 0 < q.rows Iᶜ c (Prod.mk a ⁻¹' S) := by
    filter_upwards [(back_preserving q I c).quasiMeasurePreserving.tendsto_ae.eventually h₂] with a ha
    rw [he]
    exact ha
  have cols := Majority.column (q.rows I c) (q.rows Iᶜ c) hm hrow h₃ (by
    obtain ⟨good,hg,h⟩ := h₁
    refine ⟨back I ⁻¹' good,
      (back_preserving q I c).quasiMeasurePreserving.tendsto_ae.eventually hg,?_⟩
    intro a ha x hx
    have t := h (back I a) ha (back I x) hx
    rw [← he a,← he x] at t
    exact t)
  filter_upwards [cols] with b hb
  obtain ⟨n,hn⟩ := hb
  refine ⟨n,?_⟩
  filter_upwards [hn] with a ha
  have hconst : (fun _ : I => a ⟨i,by simp⟩) = a := by
    funext j
    exact congrArg a (Subsingleton.elim _ _)
  change (a,b) ∈ S ↔
    Majority.tag (q.rows Iᶜ c) (Prod.mk (fun _ : I => a ⟨i,by simp⟩) ⁻¹' S) = n
  rw [hconst]
  exact ha

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
