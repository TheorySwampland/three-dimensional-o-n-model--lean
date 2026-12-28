module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Degree

/-! # Two-point data before removal of the flux translations

The degree slice is finite, whereas the translation equations hold on
the entire isotypic space. The mirror-square input on the latter is
only at a single axial separation. No residual reflection inequality
at different points is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Normalize the separated kernel by its radial dimension and its flux
half turn. Its value at the collision is set to zero. -/
def remove (G : Space → Form E) (S : Space → Module.End ℝ E) (m : ℕ) (d : ℝ)
    (z : Space) : Form E :=
  if z = 0 then 0 else
    (‖z‖^(2*d) * (-1:ℝ)^m) • (G z).compl₁₂ LinearMap.id (S z)

def mirrorMap (S J : Space → Module.End ℝ E) (a : Space) : Module.End ℝ E :=
  (S a).comp (J a)

theorem remove_apply {z : Space} (hz : z ≠ 0) (G : Space → Form E)
    (S : Space → Module.End ℝ E) (m : ℕ) (d : ℝ) (x y : E) :
    remove G S m d z x y = (‖z‖^(2*d) * (-1:ℝ)^m) * G z x (S z y) := by
  rw [remove, ite_eq_right hz]
  rfl

/-- Real rotation and reflection data on the ordinary and spinorial sectors. -/
structure Rotations (A : Action E) (U : Submodule ℝ E) (J : Space → Module.End ℝ E)
    (m : ℕ) (d : ℝ) where
  S : Space → Module.End ℝ E
  law : A.Law
  radial : ∃ B, A.Radial B
  finite : FiniteDimensional ℝ U
  rotate : ∀ i x, x ∈ U → A.T i x ∈ U
  actual : ∀ a, ∀ x ∈ sector A U m d, J a x ∈ sector A U m d
  flux : ∀ a, ∀ x ∈ sector A U m d, S a x ∈ sector A U m d
  fluxType : ∀ a, ∀ x ∈ isotype A m d, S a x ∈ isotype A m d
  actualType : ∀ a, Normal a → ∀ x ∈ isotype A m d, J a x ∈ isotype A m d
  ray : ∀ a, Normal a → ∀ t : ℝ, 0 < t → ∀ x ∈ isotype A m d, S (t • a) x = S a x
  reverse : ∀ a ≠ 0, ∀ x ∈ isotype A m d, S (-a) x = ((-1:ℝ)^m) • S a x
  square : ∀ a ≠ 0, ∀ x ∈ isotype A m d, S a (S a x) = ((-1:ℝ)^m) • x
  involution : ∀ a, Normal a → ∀ x ∈ isotype A m d, J a (J a x) = x
  fixAxis : ∀ a, Normal a → ∀ x ∈ isotype A m d, S a (J a x) = J a (S a x)
  conjugate : ∀ a, Normal a → ∀ z ≠ 0, ∀ x ∈ isotype A m d,
    S (-(turn a z)) (J a x) = ((-1:ℝ)^m) • J a (S z x)
  axis_turn : ∀ i j x, J (basis i) (A.T j x) =
    if i = j then A.T j (J (basis i) x) else -A.T j (J (basis i) x)
  face_turn : ∀ x, J face (A.T 2 x) = -A.T 2 (J face x)
  scalar : m = 0 → ∀ a, Normal a → ∀ x ∈ sector A U m d, S a x = x
  spinor : m = 1 → ∀ x ∈ sector A U m d,
    Real.sqrt 2 • S face x = S (basis 0) x + S (basis 1) x
  vector : m = 2 → Nonempty (VectorFrame
    (fun a => (J a).restrict (actual a)) (fun a => (S a).restrict (flux a)))
  spinTwo : m = 4 → ∀ i, ∀ x ∈ sector A U m d, S (basis i) x = half A i x
  transport : m = 4 → ∃ D : E ≃ₗ[ℝ] E, ∀ x ∈ sector A U m d,
    D x ∈ sector A U m d ∧ D (S face x) = S (basis 2) (D x) ∧
      D ((A.T 0 + A.T 1) x) = Real.sqrt 2 • A.T 2 (D x)
  orthogonal : m = 4 → ∀ a b, Normal a → Normal b → ⟪a,b⟫_ℝ = 0 →
    ∀ x ∈ sector A U m d, mirrorMap S J a (mirrorMap S J b x) =
      mirrorMap S J b (mirrorMap S J a x)
  central : m = 4 → ∀ x ∈ sector A U m d, S (basis 0) (S (basis 1) (S (basis 2) x)) = x

/-- The original separated two-point form, its axial normalization and
the two differential identities resulting from total flux. -/
structure Residual (A : Action E) (U : Submodule ℝ E) (J : Space → Module.End ℝ E)
    (H : ℝ → Form E) (m : ℕ) (d : ℝ) extends Rotations A U J m d where
  G : Space → Form E
  L : Space → Module.End ℝ E
  orient : Fin 3 → E ≃ₗ[ℝ] E
  last : ∀ x, orient 2 x = x
  oriented : ∀ i, ∀ x ∈ sector A U m d, orient i x ∈ sector A U m d
  axis : ∀ i, ∀ t : ℝ, 0 < t → ∀ x ∈ sector A U m d,
    G (t • basis i) x (J (basis i) x) = H t (orient i x) (orient i x)
  squareAtOne : ∀ a, Normal a → ∀ x ∈ isotype A m d, 0 ≤ G a x (J a x)
  exchange : ∀ z ≠ 0, ∀ x y, G (-z) x y = G z y x
  reflect : ∀ a, Normal a → ∀ z ≠ 0, ∀ x y, G (-(turn a z)) (J a x) (J a y) = G z x y
  simultaneous : ∀ a ≠ 0, ∀ z ≠ 0, ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d,
    G z (S a x) (S z (S a y)) = G z x (S z y)
  stable : ∀ u, ∀ x ∈ isotype A m d, L u x ∈ isotype A m d
  analytic : ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d, ∀ z ≠ 0,
    AnalyticAt ℝ (fun w => remove G S m d w x y) z
  first : ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d, ∀ z ≠ 0, ∀ u,
    fderiv ℝ (fun w => remove G S m d w x y) z u = remove G S m d z (L u x) y
  second : ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d, ∀ z ≠ 0, ∀ u,
    fderiv ℝ (fun w => remove G S m d w x y) z u = -remove G S m d z x (L u y)
  reflectL : ∀ a, Normal a → ∀ u, ∀ y ∈ isotype A m d,
    mirrorMap S J a (L u y) = -L (turn a u) (mirrorMap S J a y)
  ceiling : d ≤ 3
  growth : ∀ x ∈ sector A U m d, ∃ C : ℝ,
    ∀ᶠ r in 𝓝[>] (0 : ℝ), H r x x ≤ C * r ^ (-2*(3:ℝ))
  heat : ∃ N, A.Heat H N
  regular : m = 4 → d = 3 → ∀ x ∈ sector A U m d, ∀ y ∈ sector A U m d,
    Regular 0 (fun w => remove G S m d w x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
