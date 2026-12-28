module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Weight
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The hidden sample can be actual bounded readings on opposite sides
of the base field. Form the same reading on both reflected windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

open MeasureTheory
open scoped ComplexConjugate

variable {I Y : Type*} [MeasurableSpace Y] {u v : I → SpinTest 2} {μ : FieldLaw 2}

/-- The two copies are taken on one field, retaining all correlations. -/
def pair (u v : I → SpinTest 2) (F : (I → ℝ) → Y) (ω : Field 2) :=
  (F (read u ω), F (read v ω))

theorem measurable_pair (u v : I → SpinTest 2) {F : (I → ℝ) → Y} (hf : Measurable F) :
    Measurable (pair u v F) :=
  (hf.comp (measurable_read _)).prodMk (hf.comp (measurable_read _))

variable [TopologicalSpace Y] [CompactSpace Y] [OpensMeasurableSpace (Y × Y)]

theorem Positive.base (h : Positive μ u v) {F : (I → ℝ) → Y} (hf : Measurable F)
    (A : Y × Y → ℂ) (ha : Continuous A) (hl : ∀ x y, x.1 = y.1 → A x = A y) :
    (∫ x, conj (A x.swap) * A x ∂μ.toMeasure.map (pair u v F)) ∈ positive := by
  let W (x : I → ℝ) := (F x, F x)
  have hw : Measurable W := hf.prodMk hf
  have hi : MemLp (A ∘ W) 2 (μ.toMeasure.map (read u)) :=
    (memLp_map_measure_iff ha.aestronglyMeasurable hw.aemeasurable).mp
      (ha.memLp_of_hasCompactSupport (.of_compactSpace _))
  have hc : Continuous (fun x : Y × Y => conj (A x.swap) * A x) :=
    (Complex.continuous_conj.comp (ha.comp continuous_swap)).mul ha
  rw [integral_map (measurable_pair u v hf).aemeasurable hc.aestronglyMeasurable]
  suffices he : (fun ω => conj (A (pair u v F ω).swap) * A (pair u v F ω)) =
      fun ω => conj ((A ∘ W) (read v ω)) * (A ∘ W) (read u ω) by
    rw [he]
    exact h _ hi
  funext ω
  rw [Function.comp_apply, Function.comp_apply, hl (pair u v F ω).swap (W (read v ω)) rfl,
    hl (pair u v F ω) (W (read u ω)) rfl]

/-- Given the mirrored weights, reflection positivity on the hidden
sample follows from that of the original magnetic field. -/
def split_of_pair {T : Tilt (Y × Y)} (h : Positive μ u v) {F : (I → ℝ) → Y}
    (hf : Measurable F) (hb : T.base.toMeasure = μ.toMeasure.map (pair u v F))
    (s : Finset (Fin T.size)) (π : Equiv.Perm (Fin T.size)) (hp : s.image π = sᶜ)
    (hw : ∀ i ∈ s, ∀ x, T.weight i x.swap = T.weight (π i) x)
    (hl : ∀ i ∈ s, ∀ x y, x.1 = y.1 → T.weight i x = T.weight i y) :
    Split T where
  flip := Prod.swap
  agree x y := x.1 = y.1
  side := s
  pair := π
  image := hp
  weight := hw
  local_weight := hl
  base A ha he := by rw [hb]; exact h.base hf A ha he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection
