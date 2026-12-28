module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Sample

/-!
# A product of finite magnetic pairs

The first tensor is expanded first. Its two magnetic legs precede
the spectators, and the next pair in turn precedes that word.
Widths are physical half-separations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Fixed.Shell.Visitor (labels points)
open Insertion.Radial (Index color dir coefficient)

variable {k m n : ℕ} {K : Kernel 2} {Δ B t : ℝ}

def pair (t : ℝ) (p : Point 2 × Config 2 m) (i : Index) : Config 2 (m+2) :=
  let v := t • dir i
  Fin.cons (p.1 + v) (Fin.cons (p.1 - v) p.2)

theorem pair_visitor (t : ℝ) (p : Point 2 × Config 2 m) (i : Index) :
    pair (Real.sqrt 2 * t) p i = points t p i := rfl

def split (K : Kernel 2) (Δ B : ℝ) :
    ∀ k : ℕ, (Fin k → Tensor) → Config 2 k → (Fin k → ℝ) →
      ∀ m : ℕ, (Fin m → Fin 2) → Config 2 m → ℝ
  | 0, _, _, _, m, l, y => K m l y
  | k+1, A, x, w, m, l, y =>
    ∑ i : Index, coefficient Δ B (w 0) (A 0) i *
      split K Δ B k (Fin.tail A) (Fin.tail x) (Fin.tail w) (m+2)
        (labels l i) (pair (w 0) (x 0,y) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
