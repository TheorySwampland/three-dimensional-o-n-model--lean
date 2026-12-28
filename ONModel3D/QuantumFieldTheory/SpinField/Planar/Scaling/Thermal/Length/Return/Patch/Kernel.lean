module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Mirror
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Basic

/-! Log convexity of the axial charge-two amplitude at each positive
temperature. The propagation constant uses only a half-radius ratio,
so a different state can be chosen at every dyadic index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch

open Collision (State)
open NonGaussian Bridge Dipole
open NonGaussian.Dipole.Reflection (single continuous_single)
open NonGaussian.Qualification (amplitude)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open StatisticalMechanics.PhaseDiagram

variable {ν : State}

private theorem pair_kernel (hν : Active ν) (x y : Site) :
    fourPoint ν x x y y = Charge.kernel ν (x-y) := by
  rw [← hν.integral_kernel]
  simp only [fourPoint,sq,div_mul_div_comm]

theorem axial_logConvex (hν : Active ν) (r d : ℕ) :
    Charge.axial ν (r+d)^2 ≤ Charge.axial ν r * Charge.axial ν (r+2*d) := by
  let x : Site := Pi.single 0 ((r+d : ℕ) : ℤ)
  have h₀ : ({0,0} : Set Site) ⊆ {z | 2 * z 0 ≤ (r:ℤ)} := by simp
  have hx : ({x,x} : Set Site) ⊆ {z | (r:ℤ) ≤ 2 * z 0} := by
    simp only [Set.pair_eq_singleton, Set.singleton_subset_iff, Set.mem_ofPred_eq, x,
      Pi.single_eq_same]
    omega
  have hF := (Dipole.Reflection.continuous_single 0).mul (Dipole.Reflection.continuous_single 0)
  have hG := (Dipole.Reflection.continuous_single x).mul (Dipole.Reflection.continuous_single x)
  have hc := hν.reflection_sq_le 0 le_rfl
    ((Set.finite_singleton 0).insert 0) h₀ ((Set.finite_singleton x).insert x) hx
    hF (Label.pair_local 0 0) hG (Label.pair_local x x)
  rw [Label.pair_four, fourPoint_swap, pair_kernel hν, sub_zero] at hc
  have hu : mirrorPair ν 0 r (single x * single x) ≤ Charge.axial ν (r+2*d) := by
    let y := (Normal.axis 0).mirror r x
    change realPair ν (single x * single x) (single y * single y) ≤ _
    rw [Label.pair_four, pair_kernel hν]
    refine (hν.kernel_order.le_axis_coord (x-y) 0).trans (hν.kernel_order.antitone ?_)
    simp only [Pi.sub_apply,y,Normal.axis_mirror,axisReflection,Function.update_self,x,
      Pi.single_eq_same]
    omega
  exact hc.trans (mul_le_mul (Label.origin_bound hν 0 r) hu
    (hν.mirrorPair_nonneg_right 0 ((Set.finite_singleton x).insert x) hx hG
      (Label.pair_local x x)) (hν.kernel_pos _).le)

theorem amplitude_logConvex (hν : Active ν) (r d : ℕ) :
    amplitude ν (r+d)^2 ≤ amplitude ν r * amplitude ν (r+2*d) := by
  have h := Real.sqrt_le_sqrt (axial_logConvex hν r d)
  have hn : ∀ n, 0 ≤ Charge.axial ν n := fun _ => (hν.kernel_pos _).le
  rw [Real.sqrt_sq (hn _), Real.sqrt_mul (hn _)] at h
  rwa [amplitude, Real.sq_sqrt (hn _)]

/-- A single charge record controls every prescribed multiple.
The constant is chosen before both the temperature and the radius. -/
theorem amplitude_multiple (ρ : ℝ) {C : ℝ} (hC : 1 ≤ C) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν : State}, Active ν →
      ∀ i : ℕ, 1 ≤ i → Charge.Regular (amplitude ν) (-ρ) C (2^i) →
        c * amplitude ν (2^i) ≤ amplitude ν (L * 2^i) := by
  let b := C * ((1:ℝ)/2)^(-ρ)
  have hc := zero_lt_one.trans_le hC
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(b^(L*2))⁻¹,by positivity,?_⟩
  rintro ν hν (_|j) hi hr
  · omega
  rw [pow_succ'] at hr ⊢
  have hh := hr (2^j) (by exact Nat.one_le_pow _ _ (by decide)) (by omega)
  rw [show ((↑(2^j : ℕ) : ℝ) / ↑(2 * 2^j : ℕ)) = 1 / 2 by
    push_cast
    field_simp] at hh
  have he := Decay.Growth.convex_extend hν.amplitude_pos (amplitude_logConvex hν)
    (2^j) (2^j) (L*2)
  rw [← two_mul, Nat.mul_assoc L] at he
  have htail : amplitude ν (2*2^j + L*(2*2^j)) ≤ amplitude ν (L*(2*2^j)) :=
    hν.amplitude_antitone (Nat.le_add_left _ _)
  have hx := he.trans (mul_le_mul (pow_le_pow_left₀ (hν.amplitude_pos _).le hh (L*2))
    htail (hν.amplitude_pos _).le (pow_nonneg (mul_pos hb (hν.amplitude_pos _)).le _))
  rw [inv_mul_le_iff₀ (pow_pos hb _)]
  apply le_of_mul_le_mul_left _ (pow_pos (hν.amplitude_pos (2*2^j)) (L*2))
  rw [pow_succ, mul_pow] at hx
  exact hx.trans_eq (by unfold b; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch
