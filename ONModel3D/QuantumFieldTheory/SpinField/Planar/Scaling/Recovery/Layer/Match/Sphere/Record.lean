module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Definition

/-! A finite row of magnetic windows followed by a continuous
readout. The windows move together and the readout is held fixed.
Different rows can have unrelated index types. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (placeTest kelvin kelvin_acts)

structure Row where
  index : Type
  [finite : Fintype index]
  color : index → Fin 2
  test : index → RealTest
  rule : (index → ℝ) → ℝ
  continuous : Continuous rule

attribute [instance] Row.finite

namespace Row

def apply (X : Row) := observe X.color X.test X.rule

def map (X : Row) (g : RealTest → RealTest) : Row :=
  { X with test := g ∘ X.test }

def join (X Y : Row) (a b : ℝ) : Row where
  index := X.index ⊕ Y.index
  color := Sum.elim X.color Y.color
  test := Sum.elim X.test Y.test
  rule z := a * X.rule (fun i => z (.inl i)) + b * Y.rule (fun i => z (.inr i))
  continuous :=
    (continuous_const.mul (X.continuous.comp (continuous_pi fun _ => continuous_apply _))).add
      (continuous_const.mul (Y.continuous.comp (continuous_pi fun _ => continuous_apply _)))

def compact (X : Row) : Prop := ∀ i, HasCompactSupport ⇑(X.test i)

def good (X : Row) : Prop := ∀ i, UniqueCFT.Kelvin.Good (X.test i)

def inside (X : Row) : Prop := Inside X.test

def move (X : Row) (Δ : ℝ) (s : Spacing) (p : Point 2) :=
  X.map (placeTest Δ s p)

def invert (X : Row) (Δ : ℝ) := X.map (kelvin Δ)

def square (μ : FieldLaw 2) (X : Row) : Prop :=
  Integrable (fun ω => X.apply ω ^ 2) μ.toMeasure

variable {X Y : Row}

theorem continuous_apply (X : Row) : Continuous X.apply :=
  X.continuous.comp (continuous_pi fun _ => continuous_eval_const _)

theorem join_apply (X Y : Row) (a b : ℝ) (ω : Field 2) :
    (X.join Y a b).apply ω = a * X.apply ω + b * Y.apply ω := rfl

theorem map_apply (X : Row) (g : RealTest → RealTest) (ω : Field 2) :
    (X.map g).apply ω = X.rule fun i => ω (componentTest (X.color i) (g (X.test i))) := rfl

theorem join_map_apply (X Y : Row) (a b : ℝ) (g : RealTest → RealTest) (ω : Field 2) :
    ((X.join Y a b).map g).apply ω =
      a * (X.map g).apply ω + b * (Y.map g).apply ω := rfl

theorem good.compact (h : X.good) : X.compact := fun i => (h i).1

theorem inside.good (h : X.inside) : X.good := fun i => (h i).1

theorem inside.join (hx : X.inside) (hy : Y.inside) (a b : ℝ) :
    (X.join Y a b).inside := by
  rintro (i | j)
  · exact hx i
  exact hy j

theorem good.invert (h : X.good) (Δ : ℝ) :
    (X.invert Δ).good := fun i => (kelvin_acts Δ).good (h i)

theorem invert_invert (h : X.good) (Δ : ℝ) :
    (X.invert Δ).invert Δ = X := by
  have he : kelvin Δ ∘ (kelvin Δ ∘ X.test) = X.test :=
    funext fun i => (kelvin_acts Δ).twice (h i)
  simp only [invert,map,he]

end Row
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
