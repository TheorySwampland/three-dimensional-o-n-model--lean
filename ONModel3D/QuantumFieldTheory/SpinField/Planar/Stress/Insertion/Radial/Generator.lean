module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Space

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Infinitesimal translations, special conformal transformations, rotations
and changes of scale on finite point configurations. -/

variable {n : ℕ} (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)

def translation (n : ℕ) (i : Fin 3) : Config 2 n := fun _ => axis i

def special (x : Config 2 n) (i : Fin 3) : Config 2 n :=
  fun k => (2 * x k i) • x k - (radius (x k) ^ 2) • axis i

def angular (x : Config 2 n) (i j : Fin 3) : Config 2 n :=
  fun k => x k j • axis i - x k i • axis j

def specialCoefficient (x : Config 2 n) (i : Fin 3) : ℝ := 2 * Δ * ∑ k, x k i

variable (l : Fin n → Fin 2) (x : Config 2 n)

def P (i : Fin 3) : Space G Δ :=
  fderiv ℝ (state G Δ l) x (translation n i)

def K (i : Fin 3) : Space G Δ :=
  fderiv ℝ (state G Δ l) x (special x i) + specialCoefficient Δ x i • state G Δ l x

def M (i j : Fin 3) : Space G Δ :=
  fderiv ℝ (state G Δ l) x (angular x i j)

def D : Space G Δ :=
  fderiv ℝ (state G Δ l) x x + (n * Δ) • state G Δ l x

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
