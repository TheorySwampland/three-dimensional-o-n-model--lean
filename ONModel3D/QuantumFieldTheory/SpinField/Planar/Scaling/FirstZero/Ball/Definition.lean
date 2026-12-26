module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Comparison
public import UniqueCFT.Conformal.Kelvin.Jacobian

/-! The inverse map acts on tests that stay away from its pole. We
use its linear extension only through restrictions to these tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (Good positions)

structure Shape (h r : ℝ) : Prop where
  pos : 0 < r
  away : r < h
  fixed : h ^ 2 - r ^ 2 = 1

def Acts (δ : ℝ) (T : RealTest →ₗ[ℝ] RealTest) : Prop :=
  ∀ (f : RealTest), Good f → ∀ x : Point 2,
    T f x = radius x ^ (2 * δ - 6) * f (UniqueCFT.Kelvin.inv x)

def Away {n : ℕ} (x : Config 2 n) := ∀ i, x i ≠ 0

def weight {n : ℕ} (δ : ℝ) (x : Config 2 n) := ∏ i, radius (x i) ^ (2 * δ)

def pull {n : ℕ} (δ : ℝ) (G : Config 2 n → ℝ) (x : Config 2 n) :=
  weight (-δ) x * G (positions x)

def integrate {n : ℕ} (G : Config 2 n → ℝ) (f : Fin n → RealTest) :=
  ∫ x, G x * ∏ i, f i (x i)

def Separate {n : ℕ} (f : Fin n → RealTest) :=
  Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))

def RealWord {n : ℕ} (μ : FieldLaw 2) (l : Fin n → Fin 2) (f : Fin n → RealTest) :=
  mixedMoment μ (fun i => componentTest (l i) (f i))

def Invariant (μ : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest), (∀ i, Good (f i)) →
    Separate f → RealWord μ l f = RealWord μ l (T ∘ f)

def Analytic (K : Kernel 2) : Prop :=
  ∀ n l x, Function.Injective x → AnalyticAt ℝ (K n l) x

def Similar (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2) (r : ℝ),
      Q.transpose * Q = 1 → 0 < r →
      K n l (fun i => r • Q.mulVec (x i) + b) = r ^ (-(n : ℝ) * Δ) * K n l x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
end
