module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Sign
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Reference

/-! At a fixed wall ratio both translated terms are eventually supported in
the strict interior. The radius of the magnetic displacement tends to
infinity in lattice units and to zero in physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter Direction Determinant
open Synchronous (Reading)
open QuantumFieldTheory.SpinField.Critical.Cut (box_subset)
open scoped Topology

def distance (r : ℕ → ℝ) (N : ℕ → ℕ) (q : ℕ × ℕ) : ℕ :=
  ⌊r q.1 * N q.2⌋₊

variable {r : ℕ → ℝ} {N t : ℕ → ℕ} {J : ℕ} {F : ℕ → Frame} {X : ℕ → Reading}

theorem grows (hN : Tendsto N atTop atTop) (hr : ∀ j, 0 < r j) :
    Tendsto (distance r N) (atTop.curry atTop) atTop := by
  refine tendsto_atTop.mpr fun m => eventually_curry_iff.mpr (.of_forall fun j => ?_)
  exact (tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop (hr j))).eventually_ge_atTop m

theorem fits (hJ : 1 ≤ J) (hN : Tendsto N atTop atTop)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, J * distance r N q ≤ N q.2 := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  refine eventually_curry_iff.mpr ?_
  filter_upwards [ht.eventually_le_const (one_div_pos.mpr hj)] with j hj'
  filter_upwards [hN.eventually_ge_atTop 1] with i hi
  have h : (⌊r j * N i⌋₊:ℝ) ≤ (1/J) * N i :=
    (Nat.floor_le (mul_nonneg (hr j).le (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg _))
  rw [one_div,le_inv_mul_iff₀ hj] at h
  exact_mod_cast h

theorem support (hN : Tendsto N atTop atTop) (hf : Shifted F N t X)
    (hJ : 1 ≤ J) (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, ∀ (ν : Law) (a c : ℝ) (d : Fin 3)
      (o : Bool) (k : Fin 2),
      DependsOn (arm ν (a⁻¹ • X q.2) d (distance r N q) o c k)
        (box (N q.2 / J - 1) : Set Site) := by
  have hj : 1 ≤ 2*J := by omega
  have hx := hf.small hN hj
  have he : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, t q.2 ≤ N q.2 / (2*J) ∧
      DependsOn (X q.2) (box (t q.2) : Set Site) :=
    eventually_curry_iff.mpr (.of_forall fun _ => hx.and hf.support)
  filter_upwards [he,fits hj hN hr ht,(grows hN hr).eventually_ge_atTop 1]
    with q hq hs h₁ ν a c d o k
  have hs' : 2*distance r N q ≤ N q.2 / J :=
    (Nat.le_div_iff_mul_le hJ).mpr (by rw [mul_assoc,mul_comm _ J,← mul_assoc]; exact hs)
  have hx' : 2*t q.2 ≤ N q.2 / J := by
    rw [Nat.le_div_iff_mul_le hJ, mul_assoc, ← mul_left_comm]
    exact (Nat.le_div_iff_mul_le hj).mp hq.1
  refine arm_depends ν c k ?_ (by omega)
  have hx'' := hq.2.mono (Finset.coe_subset.mpr (box_subset
    (by omega : t q.2 ≤ N q.2 / J - 1)))
  intro σ τ heq
  simp only [ContinuousMap.smul_apply, hx'' heq]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
end
