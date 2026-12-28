module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template

/-! # Residual action on a primary in the two cubic types

Here `J` acts by lattice reflections and `S` by half turns of the
flux rotation. Only three coordinate mirrors and one face mirror
are used for the degree estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ} {q : ℝ} {c : Part}

/-- A copy of the spin-one representation, allowing multiplicity. Only its
coordinate projections and the half turn of the last axis are needed. -/
structure VectorFrame (J S : Space → Module.End ℝ W) where
  P : Fin 3 → Module.End ℝ W
  decompose : ∀ A, A = P 0 A + P 1 A + P 2 A
  halfTurn : ∀ i j A, S (basis i) (P j A) = if i = j then P j A else -P j A
  mirror : ∀ i j A, J (basis i) (P j A) = P j (J (basis i) A)
  faceTurn : ∀ A, S face (P 2 A) = -P 2 A
  faceMirror : ∀ A, J face (P 2 A) = P 2 (J face A)

/-- Real residual two-point function `F` and the half turns on its primary space.
The spin parameter `m` is twice the flux spin. -/
structure Primary (m : ℕ) (q : ℝ) (W : Type) [AddCommGroup W] [Module ℝ W] where
  F : Space → W →ₗ[ℝ] W →ₗ[ℝ] ℝ
  J : Space → Module.End ℝ W
  S : Space → Module.End ℝ W
  growth : ∀ A B, Growth q (fun x => F x A B)
  exchange : ∀ x A B, F (-x) A B = F x B A
  square : ∀ a, Normal a → ∀ A, S a (J a (S a (J a A))) = ((-1 : ℝ) ^ m) • A
  mirror : ∀ a, Normal a → ∀ x A B,
    F (-(turn a x)) (S a (J a A)) (S a (J a B)) = ((-1 : ℝ) ^ m) * F x A B
  gram : ∀ a, Normal a → ∀ A, Gram a (fun x => F x A (S a (J a A)))
  definite : ∀ i A, A ≠ 0 → 0 < F (basis i) A (S (basis i) (J (basis i) A))
  scalarAction : m = 0 → ∀ a, Normal a → ∀ A, S a A = A
  spinorAction : m = 1 → ∀ A, Real.sqrt 2 • S face A = S (basis 0) A + S (basis 1) A
  vectorAction : m = 2 → Nonempty (VectorFrame J S)

/-- Both fixed polarizations are eigenvectors of these four reflections. -/
def sign : Part → ℝ
  | .diagonal => 1
  | .shear => -1

structure Aligned (J : Space → Module.End ℝ W) (c : Part) (A : W) : Prop where
  ne : A ≠ 0
  first : J (basis 0) A = sign c • A
  second : J (basis 1) A = sign c • A
  third : J (basis 2) A = A
  diagonal : J face A = (-sign c) • A

/-- A nonzero primary in the specified cubic polarization. -/
def Target (c : Part) (m : ℕ) (q : ℝ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℝ W) (p : Primary m q W) (A : W),
    Aligned p.J c A

namespace Primary

variable (p : Primary m q W)

def C (a : Space) : Module.End ℝ W := (p.S a).comp (p.J a)

def entry (a : Space) (A : W) (x : Space) : ℝ := p.F x A (p.C a A)

def odd (a : Space) (A : W) (x : Space) : ℝ := p.entry a A x - p.entry a A (-x)

theorem C_apply (a : Space) (A : W) : p.C a A = p.S a (p.J a A) := rfl

theorem C_squared {a : Space} (ha : Normal a) (A : W) :
    p.C a (p.C a A) = ((-1 : ℝ) ^ m) • A := p.square a ha A

theorem entry_pos {A : W} (hA : A ≠ 0) (i : Fin 3) : 0 < p.entry (basis i) A (basis i) :=
  p.definite i A hA

theorem entry_swap {a : Space} (ha : Normal a) (A : W) (x : Space) :
    p.entry a (p.C a A) x = ((-1 : ℝ) ^ m) * p.entry a A (-x) := by
  rw [entry, entry, p.C_squared ha, map_smul, smul_eq_mul, p.exchange]

theorem entry_turn {a : Space} (ha : Normal a) (A : W) (x : Space) :
    p.entry a A (turn a x) = p.entry a A x := by
  have h := p.mirror a ha x A (p.C a A)
  change p.F (-(turn a x)) (p.C a A) (p.C a (p.C a A)) = _ at h
  rw [p.C_squared ha, map_smul, smul_eq_mul, p.exchange] at h
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) h

theorem odd_parity (a : Space) (A : W) (x : Space) :
    p.odd a A (-x) = -p.odd a A x := by simp [odd]

end Primary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
