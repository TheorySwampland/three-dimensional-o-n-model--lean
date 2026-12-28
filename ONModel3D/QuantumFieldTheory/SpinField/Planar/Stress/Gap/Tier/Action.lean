module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Generate

/-! # The standard tensor action on the selected spin-two copy

The flux half turn and the corresponding coordinate reflection differ by
a central minus sign in three dimensions. The two tensor slots cancel
that sign. The residual involution fixes the orbit of the initial
polarization, so the same formula holds for the actual lattice action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ} {q : ℝ}
    {p : Primary m q W} {c : Part} {G : Tensor → Module.End ℝ W}

/-- Matrix notation for the action on the lattice, with the product law
needed only on products of allowed mirrors. -/
structure Lattice (p : Primary m q W) (G : Tensor → Module.End ℝ W) : Prop where
  one : ∀ x, G 1 x = x
  mul : ∀ U V, Generated U → Generated V → ∀ x, G (U*V) x = G U (G V x)
  mirror : ∀ a, CubicNormal a → ∀ x, G (reflection a.ofLp) x = p.J a x

/-- A tensor copy for the flux representation. Multiplicities are
allowed and the trace and antisymmetric slots may be in the kernel. -/
def FluxTensor (p : Primary 4 0 W) (T : Tensor →ₗ[ℝ] W) : Prop :=
  ∀ a, CubicNormal a → ∀ B, p.S a (T B) =
    T ((-reflection a.ofLp) * B * (-reflection a.ofLp).transpose)

namespace Cubic

variable {p : Primary 4 0 W} {T : Tensor →ₗ[ℝ] W}

theorem tensor_matrix (h : Cubic p) (hG : Lattice p G) (hT : FluxTensor p T)
    {Q : Tensor} (hQ : Generated Q) {B : Tensor} (hB : p.C (basis 0) (T B) = T B) :
    G Q (T B) = T (Q * B * Q.transpose) ∧
    p.C (basis 0) (T (Q * B * Q.transpose)) = T (Q * B * Q.transpose) := by
  induction hQ generalizing B with
  | one => simpa [hG.one] using hB
  | @mirror a ha =>
    have he := hT a ha B
    rw [Matrix.transpose_neg, neg_mul, neg_mul_neg] at he
    rw [hG.mirror a ha, h.acts (by norm_num) hB ha, ← he]
    exact ⟨rfl, h.stable hB ha⟩
  | @mul U V hU hV ihU ihV =>
    obtain ⟨heV,hiV⟩ := ihV hB
    rw [hG.mul U V hU hV,heV,Matrix.transpose_mul]
    simpa only [Matrix.mul_assoc] using ihU hiV

/-- The action in the problem's `cubeMatrix` convention, including inversion. -/
theorem spin_two (h : Cubic p) (hG : Lattice p G) (hT : FluxTensor p T)
    {B : Tensor} (hB : Aligned p.J c (T B)) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    G (cubeMatrix π s) (T B) =
      T (cubeMatrix π s * B * (cubeMatrix π s).transpose) :=
  (h.tensor_matrix hG hT (cube_generated π s) (h.aligned (by norm_num) hB)).1

end Cubic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
