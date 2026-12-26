module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Tilt

/-! The two transverse axes in an arbitrary real background. The covariance
comparison is an equality at zero added field. The Ward identities remove
one factor of the field before differentiating at zero, as in disorder/stiff (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open Filter LeeYang MvPolynomial
open FixedCenter.Large.Projection
open ExternalField.Decay (graphAction covariance_le_pair)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {w : V → Fin N → ℝ} {j k : Fin N}

theorem compare (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e) (hj : ∀ x, w x j = 0) (x a : V) :
    expect u v J w (pairing k j x a) ≤ expect u v J w (X (x,k)) * expect u v J w (X (a,k)) := by
  have hc := (le_abs_self _).trans (covariance_le_pair (u := u) (v := v) (A := 0) hJ hj
    (fun _ _ => le_rfl) (fun _ => rfl) hjk hjk x a)
  rw [covariance, ExternalField.Decay.pair] at hc
  rw [pairing, map_sub]
  simp only [expect_apply, funext (ev_mul _ _), funext (ev_X _)]
  linarith only [hc]

theorem compare_tilt (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e)
    (hj : ∀ x, w x j = 0) (hk : ∀ x, w x k = 0) (g : V → ℝ) (x a : V) {t : ℝ} (ht : 0 < t) :
    let L := expect u v J (tilt w k g t)
    t⁻¹ * L (X (x,j) * X (a,k) * leg j g) ≤ L (X (x,j) * leg j g) * L (X (a,j) * leg j g) := by
  intro L
  have hj' := tilt_other hj hjk g t
  have hk' := tilt_axis hk g t
  have hm (r : V) : L (X (r,k)) = t * L (X (r,j) * leg j g) := by
    have h := ward_single (u := u) (v := v) (J := J) hjk hj' hk'
      (p := 1) (Derivation.map_one_eq_zero _) r
    rw [mul_one, mul_one, leg_smul, mul_left_comm, expect_C_mul] at h
    exact h
  have he : L (pairing k j x a) = t * L (X (x,j) * X (a,k) * leg j g) := by
    have h := ward_pair (u := u) (v := v) (J := J) hjk hj' hk'
      (p := 1) (Derivation.map_one_eq_zero _) x a
    rw [mul_one, mul_one, leg_smul, mul_left_comm _ (C t), expect_C_mul] at h
    exact h
  have hc : L (pairing k j x a) ≤ L (X (x,k)) * L (X (a,k)) := compare hjk hJ hj' x a
  rw [he, hm, hm] at hc
  rw [inv_mul_le_iff₀ ht]
  exact le_of_mul_le_mul_left (hc.trans_eq (by ring)) ht

/-- A common signed table on the two moving legs. The two fixed legs are arbitrary. -/
theorem cross (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e)
    (hj : ∀ x, w x j = 0) (hk : ∀ x, w x k = 0) (g : V → ℝ) (x a : V) :
    expect u v J w (X (x,j) * X (a,k) * leg j g * leg k g) ≤
      expect u v J w (X (x,j) * leg j g) * expect u v J w (X (a,j) * leg j g) := by
  have hz : expect u v J w (X (x,j) * X (a,k) * leg j g) = 0 := by
    refine expect_odd hk fun σ => ?_
    simp [ev_leg, reflect_eq, reflect_ne hjk, projection_reflect_ne hjk]
  refine le_of_tendsto_of_tendsto (tendsto_odd (k := k) g hz)
    ((tendsto_tilt (k := k) g _).mul (tendsto_tilt (k := k) g _)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact compare_tilt hjk hJ hj hk g x a ht

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
