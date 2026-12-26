module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Model.Gaussian
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Normalization

/-! The local affinity input of doubling/affinity.md (3), written
on ordered transverse coordinates at the zeroth spin axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open Model (K)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {β ρ ε δ : ℝ}

def factor (ρ : ℝ) (r : ℕ) (a : Rotor.Field N) : ℂ :=
  Real.exp (-ρ * (∑ i, a i ^ 2) / (2*r) - Shape.d N * Shape.B r)

def test (β : ℝ) (r : ℕ) (g : GroupO N) (y : Square L) (h : H N) : ℂ :=
  Affinity.I β r (g * h.val) y

def Input (N : ℕ+) (β ρ : ℝ) (r : ℕ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in Shape.widths,
    ∀ a : Rotor.Field N, ‖a‖ ≤ M → ∀ h : H N, ∀ y : Square L,
      ‖(Affinity.I β r (Rotor.turn L a * h.val) y : ℂ) -
        factor ρ r a * Fock.partition r (Fock.translation y) h‖ < ε

theorem continuous_test (β : ℝ) (r : ℕ) (g : GroupO N) (y : Square L) :
    Continuous (test β r g y) :=
  Complex.continuous_ofReal.comp ((Affinity.continuous_I N β r y).comp
    (continuous_const.mul continuous_subtypeVal))

theorem norm_factor (hρ : 0 < ρ) (hr : 0 < r) (a : Rotor.Field N) :
    ‖factor ρ r a‖ ≤ 1 := by
  rw [factor, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff]
  exact sub_nonpos.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))
      (mul_nonneg (Shape.d_nonneg N) (Shape.B_nonneg hr)))

theorem factor_zero (N : ℕ+) (ρ : ℝ) (r : ℕ) :
    factor ρ r (0 : Rotor.Field N) = (Real.exp (-(Shape.d N * Shape.B r)) : ℂ) := by
  simp [factor]

theorem turn_zero (N L : ℕ+) : Rotor.turn L (0 : Rotor.Field N) = 1 := by
  simp [Rotor.turn, Casimir.rot_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local
end
