module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Vary.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Upgrade

/-! Products and linear combinations of digit tables are preserved
by their ambient action and by passage to the full ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

variable {D : Index → Finset Bit} {V : Ultrafilter Index}

theorem Table.read_mul {T X Y : Table D} (hf : ∀ᶠ p in V, D p ⊆ Patch.total p)
    (h : ∀ p, T.matrix p = X.matrix p * Y.matrix p) : T.read V = X.read V * Y.read V := by
  apply Ultra.operator_mul
  filter_upwards [hf] with p hp
  rw [T.family_apply hp,X.family_apply hp,Y.family_apply hp,h,onRegion_mul]

theorem Table.read_linear {T X Y : Table D} (hf : ∀ᶠ p in V, D p ⊆ Patch.total p)
    (c d : ℂ) (h : ∀ p, T.matrix p = c • X.matrix p + d • Y.matrix p) :
    T.read V = c • X.read V + d • Y.read V := by
  have he : ∀ᶠ p in V, T.family.val p = c • X.family.val p + d • Y.family.val p := by
    filter_upwards [hf] with p hp
    rw [T.family_apply hp,X.family_apply hp,Y.family_apply hp,h]
    simp only [← Edge.regionHom_apply,map_add,map_smul]
  apply Ultra.operator_ext
  intro x
  change Ultra.operator V T.family (Ultra.vector V x) =
    c • Ultra.operator V X.family (Ultra.vector V x) + d • Ultra.operator V Y.family (Ultra.vector V x)
  rw [Ultra.operator_vector,Ultra.operator_vector,Ultra.operator_vector,
    ← map_smul (Ultra.vector V) c,← map_smul (Ultra.vector V) d,← map_add (Ultra.vector V)]
  apply Ultra.vector_eq
  filter_upwards [he] with p hp
  rw [Ultra.act_apply,hp]
  rfl

local notation "Pattern" => UniqueCFT.Entropy.Pattern

theorem Table.diagonal_bound (T : Table D) {f : ∀ p, Pattern (D p) → ℂ}
    (h : ∀ p, T.matrix p = diagonal (f p)) : ∃ C : ℝ, 0 < C ∧ ∀ p x, ‖f p x‖ ≤ C := by
  obtain ⟨L,hL⟩ := T.bounded
  refine ⟨max L 1,zero_lt_one.trans_le (le_max_right _ _),fun p => ?_⟩
  have hh := (hL p).trans (le_max_left L 1)
  rw [h,Matrix.l2_opNorm_diagonal] at hh
  exact (pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_right L 1))).mp hh

theorem Table.read_parts {F : ℕ → Finset Bit}
    (T : Table (fun p => F p.1)) (hf : ∀ᶠ p in V, F p.1 ⊆ Patch.total p)
    {f : ∀ p : Index, Pattern (F p.1) → ℂ} (h : ∀ p, T.matrix p = diagonal (f p))
    {C : ℝ} (hc : 0 < C)
    (h₁ : ∀ p x, |C⁻¹ * (f p x).re| ≤ 1) (h₂ : ∀ p x, |C⁻¹ * (f p x).im| ≤ 1) :
    T.read V = (C:ℂ) • (varying F (fun p x => C⁻¹ * (f p x).re) h₁).read V +
      ((C:ℂ) * Complex.I) • (varying F (fun p x => C⁻¹ * (f p x).im) h₂).read V := by
  refine Table.read_linear hf _ _ fun p => ?_
  simp only [h,varying,← diagonal_smul,diagonal_add]
  congr 1
  funext x
  have hC : (C:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv]
  rw [mul_inv_cancel_left₀ hC,mul_comm (C:ℂ) Complex.I,mul_assoc Complex.I,
    mul_inv_cancel_left₀ hC,mul_comm Complex.I,Complex.re_add_im]

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
