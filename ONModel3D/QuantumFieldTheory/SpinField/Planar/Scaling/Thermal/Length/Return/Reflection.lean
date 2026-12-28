module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Reading

/-! Reflection on the two actual windows of a subcritical row. The
monotonicity of the second harmonic comes from the free-state mirror
order, which does not use divergence of the susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open NonGaussian Dipole.Reflection
open Dipole (realPair mirrorPair)
open Collision (State)
open Collision.Fusion (Window smear B)
open Collision.Fusion.Estimate
  (far H Reflection window_norm far_norm smear_pair smear_continuous smear_local)

variable {ν : State} {r R : ℕ} {w : Site → ℝ}

private theorem window_bound (hν : Active ν) (hr : 0 < r)
    (hw : Window r w) (x : Site) :
    (∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), H ν x u v) ≤
      (r : ℝ)^6 * realPair ν (smear r w ^ 2) (single x ^ 2) := by
  have hu (u : Site) (h : u ∈ box (5*r/2)) : w u = (r : ℝ)⁻¹ ^ 3 :=
    le_antisymm (hw.upper u) (hw.lower u h)
  have hs : box (5*r/2) ⊆ box (3*r) := Critical.Cut.box_subset (by omega)
  have hn (u v : Site) : 0 ≤ w u * w v * H ν x u v :=
    mul_nonneg (mul_nonneg (hw.nonneg _) (hw.nonneg _)) (hν.H_nonneg _ _ _)
  rw [smear_pair]
  calc
    _ = (r : ℝ)^6 * ∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), w u * w v * H ν x u v := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u h => Finset.sum_congr rfl fun v h' => ?_
      rw [hu u h, hu v h']
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => hn u v)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun u _ _ =>
        Finset.sum_nonneg fun v _ => hn u v

theorem reflection (hν : Active ν) : Reflection ν := by
  intro r R hr hR w hw
  have hA : (box (3*r) : Set Site) ⊆ {x | 2 * x 0 ≤ 4 * (R : ℤ)} := by
    intro x hx
    have hu := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)).2
    change 2 * x 0 ≤ 4 * (R : ℤ)
    omega
  have hB : {far R} ⊆ {x : Site | 4 * (R : ℤ) ≤ 2 * x 0} := by
    rw [Set.singleton_subset_iff]
    simp only [Set.mem_ofPred_eq, far, Pi.single_eq_same]
    omega
  have hc : Continuous (smear r w ^ 2) := (smear_continuous r w).pow 2
  have hh := hν.reflection_sq_le 0 (le_refl (4 * (R : ℤ))) (Finset.finite_toSet _) hA
    (Set.finite_singleton _) hB hc (smear_local r w)
    (show Continuous (single (far R) ^ 2) from (Dipole.Reflection.continuous_single _).pow 2)
    (fun σ τ h => congrArg (· ^ 2) (Dipole.Reflection.single_local _ σ τ h))
  have hn := hν.mirrorPair_nonneg_left 0 (Finset.finite_toSet _) hA hc (smear_local r w)
  rw [far_norm] at hh
  have hk : Charge.axial ν (4 * R) ≤ B ν R ^ 2 := by
    rw [B, Qualification.amplitude, Real.sq_sqrt (show 0 ≤ Charge.axial ν R from (hν.kernel_pos _).le)]
    exact hν.kernel_order.antitone (by omega)
  have hm := hh.trans (mul_le_mul_of_nonneg_left hk hn)
  rw [window_norm] at hm
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => hν.H_nonneg _ u v) (window_bound hν hr hw (far R)) 2).trans ?_
  rw [mul_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
