module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram.Definition

/-! A finite test for the part of the opening cost above a given cutoff.
The pair sum is restricted to a neighborhood of the diagonal. The
three-point sum uses only triples with all three pairs outside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type}

def apart (A : Finset (I × I)) (u : I × I × I) : Prop :=
  (u.1, u.2.1) ∉ A ∧ (u.1, u.2.2) ∉ A ∧ u.2 ∉ A

open scoped Classical in
def separated [Fintype I] (A : Finset (I × I)) : Finset (I × I × I) :=
  Finset.univ.filter (apart A)

def triple (i j k : I) : Test I := fun _ y =>
  (1 - 2 * y i ^ 2) * (1 - 2 * y j ^ 2) * (1 - 2 * y k ^ 2)

variable [Fintype I] [Fintype E]

def cost (g : Graph I E) (w : I → ℝ) (A : Finset (I × I)) (K t : ℝ) : Test I :=
  fun u y => t * (3 * (∑ ij ∈ A, w ij.1 * w ij.2 * pair (response g 1 ij.1 ij.2) ij.1 ij.2 u y) +
    K⁻¹ * (∑ a ∈ separated A, w a.1 * w a.2.1 * w a.2.2 * triple a.1 a.2.1 a.2.2 u y))

/-- A test on full spin pairs corresponding to the quadratic
difference-angle insertion. -/
def physicalPair (G : ℝ) (i j : I) (s : Sample I) : ℝ :=
  overlap s i / 2 * (overlap s j / 2) +
    word (spin s) [(true,i),(false,i)] [(true,j),(false,j)] / 2 -
    2 * G * ((word (spin s) [(true,i)] [(true,j)] +
      word (spin s) [(false,i)] [(false,j)] - word (spin s) [(true,i)] [(false,j)] -
        word (spin s) [(false,i)] [(true,j)]) / 2) + G ^ 2

def physicalCost (g : Graph I E) (w : I → ℝ) (A : Finset (I × I)) (K t : ℝ) (s : Sample I) : ℝ :=
  t * (3 * (∑ ij ∈ A, w ij.1 * w ij.2 * physicalPair (response g 1 ij.1 ij.2) ij.1 ij.2 s) +
    K⁻¹ * (∑ a ∈ separated A, w a.1 * w a.2.1 * w a.2.2 *
      (overlap s a.1 / 2 * (overlap s a.2.1 / 2) * (overlap s a.2.2 / 2))))

def field (w : I → ℝ) (s : Sample I) := ∑ i, w i * (overlap s i / 2)

def block (g : Graph I E) (v : I → ℝ) (p n : List I) (F : Sample I → ℝ) : ℝ :=
  mean g fun s => word (folded s) (p.map (Prod.mk true)) (n.map (Prod.mk true)) * tilt v s * F s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
end
