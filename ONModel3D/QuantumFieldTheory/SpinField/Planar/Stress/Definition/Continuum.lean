module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition
public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.StressTensorCorrelation

/-!
# The stress tensor of the three-dimensional XY scaling limit

Use the normalization of X627 and equations (1), (2), (7) and (8) of
the six-pair construction in xy-cft/stress/diagonal.md. The two-point
coefficient of each real spin component is one.
The same point splitting specifies the separated tensor and the contact
terms for a single smeared stress tensor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology

/-- The stress tensor two-point coefficient in the translation Ward normalization. -/
def stressCoefficient (Δ B : ℝ) : ℝ := 9 * Δ ^ 2 / (64 * Real.pi ^ 2 * B)

/-- The six unit face diagonals, one per antipodal pair. -/
def faceDirection (k : Fin 3) (s : Bool) : Point 2 :=
  (Real.sqrt 2)⁻¹ • (axis (axes k).1 + direction s • axis (axes k).2)

/-- Point splitting at x with physical half-separation h. The two new
insertions have the same internal index, summed over both real components.
The spectator list may itself contain stress tensors. -/
def splitStress (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ)
    (A : Tensor) (x : Point 2) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) : ℝ :=
  (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * h) ^ (2 * Δ - 3) / 2) *
    ∑ k : Fin 3, ∑ s : Bool,
      let u := h • faceDirection k s
      weight A k s * ∑ i : Fin 2,
        G (n + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) l))
          (Fin.cons (x + u) (Fin.cons (x - u) y))

/-- The tensor insertion at a point is the normalized limit of a spin pair.
The other insertions and their polarizations remain fixed. -/
def HasPointSplitting (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∀ A : Tensor, A.IsSymm →
      Tendsto (fun h => splitStress G Δ B h A x l y) (𝓝[>] 0)
        (𝓝 (G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y)))

/-- Pair a tensor insertion with n vector tests, summing over their internal indices.
The first position is the center of the tensor insertion. -/
def spinTestDensity {n : ℕ} (f : Fin n → SpinTest 2)
    (F : Point 2 → (Fin n → Fin 2) → Config 2 n → ℝ) (p : Point 2 × Config 2 n) : ℝ :=
  ∑ l : Fin n → Fin 2, F p.1 l p.2 * ∏ i, f i (p.2 i) (l i)

/-- Point splitting after smearing against arbitrary overlapping compact tests.
In the absence of coincidences the functional integrates the same kernel.
The trace vanishes also at contact. -/
structure IsStressInsertion (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (T : Insertion) : Prop where
  limit : ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ A : Point 2 → Tensor, IsWindow A →
      let density := fun h : ℝ => spinTestDensity f fun x l y =>
        splitStress G Δ B h (A x) x (.inl ∘ l) y
      (∀ᶠ h in 𝓝[>] 0, Integrable (density h)) ∧
      Tendsto (fun h => ∫ p, density h p) (𝓝[>] 0) (𝓝 (T n f A))
  separated : ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ A : Point 2 → Tensor, IsWindow A →
      (∀ x ∈ tsupport A, ∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) →
        Function.Injective (Fin.cons x y)) →
      let density := spinTestDensity f fun x l y =>
        G (n + 1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)
      Integrable density ∧ T n f A = ∫ p, density p
  traceless : ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ g : RealTest, HasCompactSupport ⇑g → T n f (fun x => g x • (1 : Tensor)) = 0

/-- Traceless tensor structure for two scalar fields at x and y and
the stress tensor at u. -/
def threePointPolarization (u x y : Point 2) : Tensor :=
  let v := inversion (x - u) - inversion (y - u)
  (radius v ^ 2)⁻¹ • Matrix.vecMulVec v v - (1 / 3 : ℝ) • (1 : Tensor)

/-- The scalar insertions have two-point coefficient one. The mixed
three-point coefficient is −3Δ/(8π) for each component, zero for unequal labels. -/
def HasStressThreePoint (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ i j : Fin 2, ∀ u x y : Point 2, u ≠ x → u ≠ y → x ≠ y → ∀ A : Tensor,
    G 3 ![.inr A, .inl i, .inl j] ![u, x, y] =
      if i = j then -(3 * Δ) / (8 * Real.pi) *
        (radius (x - y) ^ (3 - 2 * Δ) / (radius (u - x) ^ 3 * radius (u - y) ^ 3)) *
        (∑ a, ∑ b, A a b * threePointPolarization u x y a b)
      else 0

/-- One stress tensor with separated mixed correlation functions G and a
single-insertion functional T on the same magnetization field. The shear
coefficient B is determined by the original fourth moment. -/
structure IsConformalStressTensor (μ : FieldLaw 2) (K : Kernel 2) (Δ B : ℝ)
    (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) : Prop where
  positive : 0 < B
  shear : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)
  magnetization : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    G n (.inl ∘ l) x = K n l x
  conformal : G.IsConformal (fun _ => Δ)
  twoPoint : ∀ y : Point 2, y ≠ 0 → ∀ A D : Tensor, A.IsSymm → A.trace = 0 →
    D.IsSymm → D.trace = 0 →
    G 2 ![.inr A, .inr D] ![0, y] = stressCoefficient Δ B * reflectedPair y A D / radius y ^ 6
  threePoint : HasStressThreePoint G Δ
  splitting : HasPointSplitting G Δ B
  insertion : IsStressInsertion G Δ B T
  ward : Ward μ Δ T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
