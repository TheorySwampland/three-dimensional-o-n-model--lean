module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling

/-!
# The critical spin field in a fixed two-point unit

The scaling dimension is shared by all components. Conformal covariance
concerns the separated moments of the same field that enters reconstruction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom
open scoped Topology

variable {N : ℕ+}

/-- Euclidean length, as used in inversion and the unit two-point function. -/
def radius (x : Point 2) : ℝ := Real.sqrt (∑ i, (x i) ^ 2)

/-- One real correlation for each list of spin coordinates, evaluated only
on configurations of distinct points. -/
abbrev Kernel (N : ℕ+) : Type := (n : ℕ) → (Fin n → Fin N) → Config 2 n → ℝ

open scoped ContDiff in
/-- All kernels represent the same full Schwinger distributions away from
the diagonals. Contact terms are governed by the full field law. -/
def RepresentsSeparated (S : MomentFamily N) (K : Kernel N) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin N),
    ContDiffOn ℝ ∞ (K n l) {x | Function.Injective x} ∧
    ∀ f : Test 2 n, HasCompactSupport ⇑f →
      Disjoint (tsupport ⇑f) (coincidenceLocus 2 n) →
      let u := fun x => (K n l x : ℂ) * f x
      Integrable u ∧ S n l f = ∫ x, u x

/-- One scalar weight per insertion, including for words with mixed
internal indices. Similarities and inversion generate the conformal laws. -/
def Conformal (K : Kernel N) (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin N) (x : Config 2 n), Function.Injective x →
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      K n l (fun i => r • Q.mulVec (x i) + b) = r ^ (-(n : ℝ) * Δ) * K n l x) ∧
    ((∀ i, x i ≠ 0) → K n l (fun i => (radius (x i) ^ 2)⁻¹ • x i) =
      (∏ i, radius (x i) ^ (2 * Δ)) * K n l x)

/-- The coefficient of the power law is exactly the identity in spin space. -/
def UnitTwoPoint (K : Kernel N) (Δ : ℝ) : Prop :=
  ∀ (i j : Fin N) (x y : Point 2), x ≠ y →
    K 2 ![i, j] ![x, y] = if i = j then radius (x - y) ^ (-2 * Δ) else 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction
end
