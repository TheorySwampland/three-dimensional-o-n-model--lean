module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Mesh
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Flip
import Mathlib.Tactic

/-! The paired replacement is a coordinate permutation under two
independent draws from the common probability reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

open PhaseDiagram.Decay.Product.Square (shuffle_preserving)

def pair {A : Type} (r : A → A → A) (p : A × A) := (r p.1 p.2, r p.2 p.1)

private theorem parallel {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → A → A} {g : B → B → B}
    (hf : MeasurePreserving (pair f) (μ.prod μ) (μ.prod μ))
    (hg : MeasurePreserving (pair g) (ν.prod ν) (ν.prod ν)) :
    MeasurePreserving (pair (fun x y : A × B => (f x.1 y.1, g x.2 y.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) :=
  shuffle_preserving.comp ((hf.prod hg).comp shuffle_preserving)

private theorem rows {I A : Type} [Fintype I] [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {g : A → A → A}
    (hg : MeasurePreserving (pair g) (μ.prod μ) (μ.prod μ)) :
    MeasurePreserving (pair fun x y : I → A => fun i => g (x i) (y i))
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => μ))
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => μ)) := by
  have h := measurePreserving_arrowProdEquivProdArrow A A I (fun _ => μ) (fun _ => μ)
  exact h.comp ((measurePreserving_pi _ _ (fun _ : I => hg)).comp (h.symm _))

theorem piecewise_preserving {I A : Type} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (S : Finset I) :
    MeasurePreserving (pair fun x y : I → A => S.piecewise y x)
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => μ))
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => μ)) := by
  let f (i : I) (p : A × A) := (if i ∈ S then p.2 else p.1, if i ∈ S then p.1 else p.2)
  have hf (i : I) : MeasurePreserving (f i) (μ.prod μ) (μ.prod μ) := by
    by_cases hi : i ∈ S
    · simp only [f, ite_eq_left hi]
      exact Measure.measurePreserving_swap
    simp only [f, ite_eq_right hi]
    exact .id _
  have h := measurePreserving_arrowProdEquivProdArrow A A I (fun _ => μ) (fun _ => μ)
  exact h.comp ((measurePreserving_pi _ _ hf).comp (h.symm _))

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}
variable [Fintype V] [Fintype E]

theorem replace_preserving (G : Graph N V E) (I : Finset E) :
    MeasurePreserving (pair (replace G I))
      ((fresh G).prod (fresh G)) ((fresh G).prod (fresh G)) :=
  parallel (piecewise_preserving (sphereLaw N) (X G I))
    (piecewise_preserving (Normal.gauss G.β 0) (centers I))

theorem measurable_replace (G : Graph N V E) (I : Finset E) :
    Measurable (Function.uncurry (replace G I)) :=
  (replace_preserving G I).measurable.fst

theorem replaceWorld_preserving (G : Graph N V E) (m : ℕ) (Δ : ℝ) (I : Finset E) :
    MeasurePreserving (pair (replaceWorld (m := m) G I))
      ((freshWorld G m Δ).prod (freshWorld G m Δ))
      ((freshWorld G m Δ).prod (freshWorld G m Δ)) :=
  parallel (replace_preserving G I)
    (rows (I := Fin m) (Mesh.step (Index E) Δ)
      (piecewise_preserving (ProbabilityTheory.gaussianReal 0 Δ.toNNReal) (indices I)))

theorem measurable_replaceWorld (G : Graph N V E) (m : ℕ) (I : Finset E) :
    Measurable (Function.uncurry (replaceWorld (m := m) G I)) :=
  (replaceWorld_preserving G m 1 I).measurable.fst

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
