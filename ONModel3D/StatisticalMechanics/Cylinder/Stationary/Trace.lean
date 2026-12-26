module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Vector
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Cycle
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Chain
import Mathlib.Tactic.Ring

/-! The periodic partition at twice a positive time is the squared Hilbert–Schmidt norm of the transfer kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem partition_square (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) :
    Spectral.partition N L β (2*m) =
      ∫ x, ∫ y, ‖Spectral.power N L β m (x,y)‖^2 ∂Vacuum.law N L ∂Vacuum.law N L := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := Charge.integral_ring (Vacuum.hermitian N L β) (Spectral.positive N L hβ) (2*k)
  have h' := Large.Cylinder.integral_cycle (ρ := Vacuum.law N L) (hermitian N L β) k
  apply Complex.ofReal_injective
  rw [Spectral.partition, show 2 * (k + 1) - 2 = 2 * k by omega]
  exact h.symm.trans h'

theorem norm_power_sq (β : ℝ) (m : ℕ) (x y : Layer N L) :
    ‖Spectral.power N L β m (x,y)‖ ^ 2 =
      (wave N L β x ^ 2 * (wave N L β y ^ 2 * P N L β m x y ^ 2)) *
        Vacuum.lead N L β ^ (2*m) := by
  rw [← power_real β m x y, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← P_eq]
  rw [Nat.mul_comm 2 m, pow_mul]
  ring

theorem theta_square (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) :
    Spectral.theta N L β (Vacuum.lead N L β) (2*m) =
      ∫ z, P N L β m z.1 z.2 ^ 2 ∂(law N L β).prod (law N L β) := by
  have hi : Integrable (fun z => P N L β m z.1 z.2 ^ 2) ((law N L β).prod (law N L β)) :=
    Charge.integrable_of_continuous _ ((continuous_P N L β m).pow 2)
  rw [Spectral.theta, partition_square N L hβ hm, integral_prod _ hi,
    integral_law_real, div_eq_iff (pow_pos (Vacuum.lead_pos N L β) _).ne',
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_law_real, ← integral_const_mul, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun y => norm_power_sq β m x y)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
