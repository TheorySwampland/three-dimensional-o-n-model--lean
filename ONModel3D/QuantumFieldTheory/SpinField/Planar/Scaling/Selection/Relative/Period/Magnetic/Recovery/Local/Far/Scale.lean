module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Annulus
import Mathlib.Tactic.Ring

/-! Resolve each exterior shell in the same band. The cubic Jacobian is kept explicit for the energy insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far

open MeasureTheory Set
open QFTInfra.Foundation (Point)
open Grid (edge band)
open scoped Pointwise

variable {B R : ℝ}

theorem band_scaled (hB : 0 < B) (R : ℝ) (n : ℕ) :
    B^n • band B R 0 = band B R n := by
  have hp := pow_pos hB n
  have hh (x : Point 2) : B^n • x ∈ band B R n ↔ x ∈ band B R 0 := by
    simp only [band,mem_sdiff,mem_cube,norm_smul_of_nonneg hp.le,pow_zero,mul_one,Nat.zero_add,pow_one]
    rw [show R * B^(n+1) = B^n * (R*B) by rw [pow_succ]; ring,mul_comm R (B^n),
      mul_lt_mul_iff_right₀ hp,mul_lt_mul_iff_right₀ hp]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hh y).mpr hy
  intro hx
  refine ⟨(B^n)⁻¹ • x,(hh _).mp ?_,smul_inv_smul₀ hp.ne' _⟩
  rwa [smul_inv_smul₀ hp.ne']

theorem band_integral (hB : 0 < B) (R : ℝ) (n : ℕ) (f : Point 2 → ℝ) :
    (∫ x in band B R 0, (B^n)^3 * f (B^n • x)) = ∫ x in band B R n, f x := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [integral_const_mul,Measure.setIntegral_comp_smul_of_pos volume f _ (pow_pos hB n),hd,
    smul_eq_mul,band_scaled hB,mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ hB.ne'))]

open Critical Filter

variable {b m : ℕ} {D : Finset Site} {v : ℝ}

theorem difference (hb : Odd b) (h : 1 < b) (hv : v ≤ 1/2) (hD : D ⊆ box m)
    (f : Point 2 → ℝ) (hf : ∀ i, IntegrableOn f (strip v D i)) (n : ℕ) :
    (∫ x in band b (edge m) 0, ((b:ℝ)^n)^3 * f ((b:ℝ)^n • x)) =
      (∑ i ∈ box (Grid.level b m (n+1)), ∫ x in strip v D i, f x) -
        ∑ i ∈ box (Grid.level b m n), ∫ x in strip v D i, f x := by
  rw [band_integral (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h)),Grid.band_eq hb h hv hD,
    Grid.sum_box hv f _ hf,Grid.sum_box hv f _ hf]
  exact setIntegral_sdiff (measurableSet_ball.inter (measurable_outside v D))
    (Grid.cut_integrable hv _ hf) (Grid.nesting hb h n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far
end
