module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Product

/-! Open the middle word at a cube outside both exposed prefixes.
The denominator comes from the critical state at the outer radius,
using monotonicity of its axial correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Scaling.Thermal.Length
open Threshold (axial axial_pos axial_antitone betaChi_pos free_at_chi)

variable {ν : Law} {L : ℕ} {T : ℝ}

theorem middle (hν : IsFreeBoundaryState betaChi ν) (hij : i ≤ j)
    (hL : 4 ≤ L) (hT : 0 ≤ T) (hr : Linear.Root betaChi_pos.le T N L i)
    (ht : t = (L+8)*2^i)
    (hq : Linear.Clear q z (10*t)) (hx : ¬ cube z (10*t) x) (hy : ¬ cube z (10*t) y) :
    visit (graph N) q x y (cube z t) ≤
      ENNReal.ofReal (Linear.price T (L+8)^2 / axial ν (2^j)) *
        (mean (graph N) (box (3*t)) (place N z) y q * mean (graph N) (box (3*t)) (place N z) x q) := by
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  have hh := hr.product_bound hβ hT hL (B := L+8) (by omega) ht.ge ht.le hq hx hy
  have hax : axial ν (2^j) ≤ g betaChi i := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact axial_antitone free_at_chi (Nat.pow_le_pow_right (by decide : 0 < 2) hij)
  have h₀ := axial_pos hν (2^j)
  have hv := (mul_le_mul_of_nonneg_left hax ENNReal.toReal_nonneg).trans hh
  let m := fun a => Linear.mean (N := N) betaChi_pos.le q a z (3*t)
  have hp : ∀ a, 0 ≤ m a := fun _ => Linear.mean_nonneg _
  change _ ≤ ENNReal.ofReal _ * (ENNReal.ofReal (m y) * ENNReal.ofReal (m x))
  rw [mul_comm (ENNReal.ofReal (m y)),← ENNReal.ofReal_mul (hp x),
    ← ENNReal.ofReal_mul (by positivity),div_mul_eq_mul_div]
  refine (ENNReal.ofReal_toReal (visit_finite (graph N) hq.nonneg)).ge.trans
    (ENNReal.ofReal_le_ofReal ((le_div_iff₀ h₀).mpr ?_))
  rw [product_eq] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
