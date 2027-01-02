module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At radius one choose a growing relative cutoff. A single fixed higher sparse moment then gives any prescribed absolute tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Critical Reference Filter Finset Real WordJet TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A}
    {l : Filter ℕ} {T : ℕ → ℕ} {U : ℤ → Reference.Expansion ℕ A X}
    {ε : ℝ}

theorem stable (h : Production l T K U) (B k : ℕ) (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ a in late l T, ∀ h : Baseline U a.1 (-(a.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      ∀ S ⊆ box ⌈exp (B*(a.2:ℝ))⌉₊,
      StableLaw K B a.2 k 1 (exp (ε*a.2)) (exp (-M*a.2)) (table h S x) := by
  obtain ⟨p,hp⟩ := exists_nat_gt ((M+1)/ε)
  have hp' := (div_lt_iff₀ hε).mp hp
  filter_upwards [later_iff.mpr (h.sparse k (p+1) B 1 one_pos)] with a hs hb x hx S hS I _ P n hn hv
  refine Model.faithful _ _ zero_le_one le_rfl (exp_pos _) (p := p) ?_
  rw [table_price]
  have ht := hs x hx S hS P.prob n hn hv
  rw [one_mul] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [one_div,← exp_neg,← exp_natCast_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hp'.le (Nat.cast_nonneg (α := ℝ) a.2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
