module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Split

/-! Freeze the input letters of a private calculation. Replacing the
rows in that calculation preserves the full weight on the chosen
fiber. The exterior rows are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)

namespace Ordered

variable {I B Y : Type} {A : I → Type} [∀ i, Fintype (A i)]
    {K : Ordered I A B} {J : Ordered I A Y} {S P : Finset I}
    {r : (∀ i, A i) → Y}

/-- The postprocessing rows see the initial sample only through
the designated input letters. Unused coordinates are allowed. -/
structure Feeds (K : Ordered I A B) (J : Ordered I A Y)
    (P S : Finset I) (r : (∀ i, A i) → Y) : Prop where
  order : J.level = K.level
  input : K.Closed P
  output : J.Closed S
  apart : Disjoint P S
  reads : ∀ w z, (∀ i ∈ P, w i = z i) → r w = r z
  row : ∀ b w i, i ∈ S → K.kernel i b w = J.kernel i (r w) w

def overlay (h : K.Feeds J P S r) : Ordered I A (B × Y) where
  level := K.level
  kernel i t := if i ∈ S then J.kernel i t.2 else K.kernel i t.1
  earlier := by
    intro i t w z he
    split
    · exact J.earlier i t.2 _ _ (by rw [h.order]; exact he)
    exact K.earlier i t.1 _ _ he

private def merge (K : Ordered I A B) (J : Ordered I A Y) (h : K.level = J.level) :
    Ordered I A (B ⊕ Y) where
  level := K.level
  kernel i t := Sum.elim (K.kernel i) (J.kernel i) t
  earlier := by
    intro i t w z he
    cases t with
    | inl b => exact K.earlier i b w z he
    | inr y => exact J.earlier i y w z (by rw [← h]; exact he)

variable [Fintype I] [∀ i, Nonempty (A i)]

theorem local_change (h : K.level = J.level) (hk : K.Closed P) (hj : J.Closed P)
    {b : B} {y : Y} (he : ∀ i ∈ P, K.kernel i b = J.kernel i y)
    {f : (∀ i, A i) → ℝ} (hf : Uses P f) :
    (K.law b).mean f = (J.law y).mean f := by
  have hc : (merge K J h).Closed P := by
    intro t i hi w z hw
    cases t with
    | inl b => exact hk b i hi w z hw
    | inr y => exact hj y i hi w z hw
  have hu : ∀ i ∈ P, (merge K J h).kernel i (Sum.inl b) =
      (merge K J h).kernel i (Sum.inr y) := fun i hi => he i hi
  exact hc.local_mean hu hf

variable (h : K.Feeds J P S r)

omit [Fintype I] [∀ i, Nonempty (A i)] in
theorem Feeds.closed_input : (overlay h).Closed P := by
  intro t i hi w z he
  simpa only [overlay,ite_eq_right (disjoint_left.mp h.apart hi)] using h.input t.1 i hi w z he

omit [Fintype I] [∀ i, Nonempty (A i)] in
theorem Feeds.closed_output : (overlay h).Closed S := by
  intro t i hi w z he
  simpa only [overlay,ite_eq_left hi] using h.output t.2 i hi w z he

theorem Feeds.fiber_mass (b : B) (w : ∀ i, A i) :
    ((overlay h).law (b,r w)).mass w = (K.law b).mass w := by
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [overlay,ite_eq_left hi,h.row b w i hi]
  simp only [overlay,ite_eq_right hi]

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
