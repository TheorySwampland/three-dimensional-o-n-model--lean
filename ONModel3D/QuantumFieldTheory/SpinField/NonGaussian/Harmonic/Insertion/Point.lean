module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Label

/-! The reflected vectors and the midpoint insertion use the existing ordered point charts. Moving the inserted point through the pairing is a translation and a permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical.Rotation (Positive Spaced Start prepend mirrorPair chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)
open Half (Side Space gram axis)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}
    {i : Fin 3} {x : Config 2 k} {y : Config 2 l} {t : ℝ}

variable [f.NeBot] (h : Limit.Joint ν η f v)

open Critical.Rotation (transfer transfer_labels transfer_points chart_injective)

open Classical in
def vector (i : Fin 3) (a : Fin k → Tag) (x : Config 2 k) : Space h i :=
  if hx : Positive i x then (gram h (axis i)).vector (word a x hx) else 0

theorem vector_eq (a : Fin k → Tag) (hx : Positive i x) :
    vector h i a x = (gram h (axis i)).vector (word a x hx) := by
  rw [vector,dite_eq_left hx]

theorem inner (a : Fin k → Tag) (b : Fin l → Tag) (hx : Positive i x) (hy : Positive i y) :
    ⟪vector h i a x,vector h i b y⟫_ℂ =
      (eval ν f v (Fin.append a b) (mirrorPair i x y) : ℂ) := by
  rw [vector_eq h a hx,vector_eq h b hy,(gram h (axis i)).inner_vector]
  exact word_pair a b hx hy

theorem cast_vector {a : Fin k → Tag} {b : Fin l → Tag}
    (e : k = l) (ha : ∀ p, a p = b (p.cast e)) (hx : ∀ p, x p = y (p.cast e)) :
    vector h i a x = vector h i b y := by
  subst l
  rw [show a = b from funext ha,show x = y from funext hx]

theorem symmetric (a : Fin k → Tag) (b : Fin l → Tag) (j : Tag)
    (ht : 0 < t) (hx : Positive i x) (hy : Positive i y) :
    ⟪vector h i (Fin.cons j a) (prepend i t x),vector h i b y⟫_ℂ =
      ⟪vector h i a x,vector h i (Fin.cons j b) (prepend i t y)⟫_ℂ := by
  rw [inner h _ _ (hx.head ht) hy,inner h _ _ hx (hy.head ht)]
  have hu := chart_injective ((hx.head ht).pair hy)
  let z := t • Critical.Rotation.axis i
  have hv : Function.Injective (fun p => mirrorPair i (prepend i t x) y p + z) :=
    fun _ _ he => hu (add_right_cancel he)
  have he := reorder h (transfer k l) (Fin.append (Fin.cons j a) b) hv
  unfold z at he
  rw [transfer_labels,transfer_points,move h _ hu] at he
  exact congrArg Complex.ofReal he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
