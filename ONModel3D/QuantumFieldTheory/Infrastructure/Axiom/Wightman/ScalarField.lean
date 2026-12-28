module

public import QFTInfra.Foundation.Borchers
public import ONModel3D.QuantumFieldTheory.Infrastructure.Axiom.Wightman.Spectrum
public import ONModel3D.QuantumFieldTheory.Infrastructure.Axiom.Wightman.Analyticity

/-!
# Wightman distributions of a Hermitian scalar

Start with `IsWightman` for R0–R5 on vacuum distributions.
`WightmanFamily` packages these distributions with the analytic
boundary-value condition used for Wick rotation.

See OS II §II and the [scalar distribution axioms](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L180-L212).
-/

/-
Adapted from OSReconstruction, verification/comparator/Definitions.lean,
revision cf0904e34a7c146a9f312f601e3707dca4a87697.
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license. We separate analytic continuation
from the distribution axioms and use the common Borchers test sequence.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Axiom.Wightman

open QFTInfra.Foundation
open QFTInfra.Foundation.Minkowski

/-- R1 for a scalar under common translations and proper orthochronous
Lorentz transformations. The inverse acts on test arguments. -/
def PoincareInvariant {d : ℕ} (W : NPointFamily d) : Prop :=
  (∀ (n : ℕ) (a : Point d) (f g : Test d n),
    (∀ x, g x = f (fun i => x i + a)) → W n f = W n g) ∧
  (∀ (n : ℕ) (L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), IsProperOrthochronous L →
    ∀ f g : Test d n,
    (∀ x, g x = f (fun i => (metricAdjoint L).mulVec (x i))) → W n f = W n g)

/-- The product f* ⊗ g uses the Borchers involution on the first block.
It conjugates the value and reverses the order of those insertions. -/
def IsAdjointTensor {d n m : ℕ} (f : Test d n) (g : Test d m)
    (h : Test d (n + m)) : Prop :=
  ∀ x, h x = starRingEnd ℂ (f (fun i => x (Fin.castAdd m (Fin.rev i)))) *
    g (fun j => x (Fin.natAdd n j))

/-- R2. The quadratic form includes the vacuum component and all mixed
orders of a finite sequence, including off-diagonal terms. -/
def PositiveDefinite {d : ℕ} (W : NPointFamily d) : Prop :=
  ∀ (F : Borchers d) (H : (n m : ℕ) → Test d (n + m)),
    (∀ n m, IsAdjointTensor (F.funcs n) (F.funcs m) (H n m)) →
    0 ≤ (∑ n ∈ Finset.range (F.bound + 1),
      ∑ m ∈ Finset.range (F.bound + 1), W (n + m) (H n m)).re

/-- R3. Exchange adjacent insertions when the test vanishes unless
that pair is spacelike separated. -/
def AdjacentLocality {d : ℕ} (W : NPointFamily d) : Prop :=
  ∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f g : Test d n),
    let j : Fin n := ⟨i.val + 1, hi⟩
    (∀ x, f x ≠ 0 → Spacelike (x i - x j)) →
    (∀ x, g x = f (x ∘ Equiv.swap i j)) → W n f = W n g

/-- R4. Uniform factorization at large purely spatial translations of the
second block, for arbitrary joint Schwartz tests of either block. -/
def SpatialCluster {d : ℕ} (W : NPointFamily d) : Prop :=
  ∀ (n m : ℕ) (f : Test d n) (g : Test d m) (ε : ℝ), 0 < ε →
    ∃ R : ℝ, 0 < R ∧ ∀ a : Point d, a 0 = 0 →
      R ^ 2 < ∑ i : Fin d, (a i.succ) ^ 2 →
      ∀ t : Test d m, (∀ x, t x = g (fun j => x j - a)) →
      ∀ h : Test d (n + m),
        (∀ x, h x = f (fun i => x (Fin.castAdd m i)) * t (fun j => x (Fin.natAdd n j))) →
        ‖W (n + m) h - W n f * W m g‖ < ε

/-- The scalar distribution axioms. R0 includes normalization and Hermiticity.
The same family W supplies all entries of the finite positivity forms. -/
structure IsWightman {d : ℕ} (W : NPointFamily d) : Prop where
  linear : ∀ n, IsLinearMap ℂ (W n)
  tempered : ∀ n, Continuous (W n)
  normalized : ∀ f : Test d 0, W 0 f = f 0
  hermitian : ∀ (n : ℕ) (f g : Test d n),
    (∀ x, g x = starRingEnd ℂ (f (x ∘ Fin.rev))) → W n g = starRingEnd ℂ (W n f)
  invariant : PoincareInvariant W
  positive : PositiveDefinite W
  locality : AdjacentLocality W
  cluster : SpatialCluster W
  spectral : SpectralSupport W

/-- The relativistic data R for Wick rotation. Positive spectral support
and forward-tube analyticity are required for the same distributions. -/
structure WightmanFamily (d : ℕ) [NeZero d] where
  /-- Full Schwartz functionals at all orders. -/
  W : NPointFamily d
  axioms : IsWightman W
  analytic : ForwardAnalyticity W

end QFTInfra.Axiom.Wightman
end
