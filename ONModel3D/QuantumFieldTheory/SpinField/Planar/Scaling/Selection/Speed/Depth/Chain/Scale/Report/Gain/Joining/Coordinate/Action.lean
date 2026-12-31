module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Step

/-! The cubic dilation restricts to a linear equivalence on any
stable finite-dimensional subspace of a radial band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Dilation (W : Submodule ℝ (Hall K Δ)) (B : ℝ) where
  move : W ≃ₗ[ℝ] W
  law : ∀ y, (move y).val = B^3 • radial K Δ B y.val

theorem dilation (s : Data Q K Δ) (hB : 1 < B) [FiniteDimensional ℝ W]
    (hp : W ≤ Band (magneticExtension K) Δ p) (hi : ∀ y ∈ W, radial K Δ B y ∈ W) :
    Nonempty (Dilation W B) := by
  let A := B^3 • (radial K Δ B).toLinearMap.restrict hi
  have ha : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    have he : B^3 • radial K Δ B y.val = 0 := congrArg Subtype.val hy
    have hz := (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ (zero_lt_one.trans hB).ne')
    have hd := band_lower s.conformal s.bounded (hp y.property) (Spherical.unit_inv hB)
    change ‖y.val‖ ≤ _ * ‖radial K Δ B y.val‖ at hd
    rw [hz,norm_zero,mul_zero] at hd
    exact Subtype.ext (norm_le_zero_iff.mp hd)
  exact ⟨⟨LinearEquiv.ofBijective A ⟨ha,LinearMap.injective_iff_surjective.mp ha⟩,fun _ => rfl⟩⟩

namespace Dilation

variable (L : Dilation W B) (e : W ≃ₗ[ℝ] F)

def shift : F ≃ₗ[ℝ] F := (e.symm.trans L.move).trans e

theorem shift_read (y : W) : L.shift e (e y) = e (L.move y) := by
  simp [shift]

theorem backward (s : Data Q K Δ) (hB : 1 < B) (hp : W ≤ Band (magneticExtension K) Δ p)
    (y : W) : ‖y‖ ≤ B^(p-3) * ‖L.move y‖ := by
  have ht := zero_lt_one.trans hB
  have hd := band_lower s.conformal s.bounded (hp y.property) (Spherical.unit_inv hB)
  rw [Real.inv_rpow ht.le,Real.rpow_neg ht.le,inv_inv] at hd
  refine hd.trans_eq ?_
  change _ = B^(p-3)*‖(L.move y).val‖
  rw [L.law,norm_smul,Real.norm_of_nonneg (pow_pos ht 3).le,← mul_assoc,
    Real.rpow_sub ht,Real.rpow_ofNat,div_mul_cancel₀ _ (pow_pos ht 3).ne']
  rfl

end Dilation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
