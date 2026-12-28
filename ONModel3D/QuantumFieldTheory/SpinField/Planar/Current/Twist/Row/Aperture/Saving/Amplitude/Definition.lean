module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Definition

/-! Two independent cut pairs. A prefix ends just before the first
arrival outside its region. The first pair is read twice, recording
the separate losses of its two middle segments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {p q r s : I → ℝ} {F G : Reading I} {u v : List I}

def Unmet (u v : List I) : Prop := ∀ i ∈ u, i ∉ v

def before (D : I → Prop) (u : List I) := u.takeWhile fun i => decide (D i)

def rest (D : I → Prop) (u : List I) := u.dropWhile fun i => decide (D i)

def Clear (D H : I → Prop) (u v w z : List I) : Prop :=
  Unmet (rest D u ++ rest D v) (before D w ++ before D z) ∧
  Unmet (rest D w ++ rest D z) (before H u ++ before H v)

/-- Two unfinished paths at their first exits, retaining the sites read. -/
def traced (D : I → Prop) (a : I × I) (p : I → ℝ)
    (f : I × I → List I → (I → ℝ) → Reading I) :=
  step g D a.1 p fun e r => step g D a.2 r fun d s =>
    f (e.2,d.2) (e.1++d.1) r s

def tail (a b : I × I) (p : I → ℝ) (avoid : List I) :=
  ∑' u : List I, ∑' v : List I, if Unmet (u++v) avoid then
    bare g a.1 b.1 u * bare g a.2 b.2 v * move g (u++v) 1 p else 0

def clear (D H : I → Prop) (T : Test I) (x y : I) (U V : I × I) :=
  traced g D (x,x) 1 fun z i _ p => traced g D (y,y) 1 fun w j _ q =>
    traced g H z p fun z' k r s =>
      if T p r s ∧ Unmet k j then tail g z' U s j * tail g w V q (i++k) else 0

def Local (D : I → Prop) (T : Test I) : Prop :=
  ∀ p r s q : I → ℝ, (∀ i, ¬ D i → q i = 1) → T p r s → T (p*q) (r*q) (s*q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
