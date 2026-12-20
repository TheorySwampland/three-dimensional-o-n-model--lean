module

public import ONModel3D.StatisticalMechanics.CenterPlane.Taylor
public import ONModel3D.StatisticalMechanics.CenterPlane.Mean
public import ONModel3D.StatisticalMechanics.CenterPlane.Helmholtz
public import ONModel3D.StatisticalMechanics.CenterPlane.Parity

/-! The normal first moment and its equality case, center-plane/short.md 34–42.
The functional can have either sign. Only its exponential tests on the sphere
are ordered. The proof uses an interior minimum and the first nonzero moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x : Spin N} {L : C(Spin N,ℝ) →L[ℝ] ℝ}

theorem gap_inward (hβ : 0 < β) (h1 : L 1 = 0)
    (hs : ∀ w : Spin N, 0 ≤ gap L β x w.val) {u : SpinSpace N}
    (hu : ⟪x.val,u⟫_ℝ ≤ 0) : 0 ≤ L (probe u) := by
  suffices 0 ≤ moment L 1 u by simpa only [moment,pow_one] using this
  refine on_closed_half (continuous_moment L 1) (fun v hv =>
    moment_nonneg_of_inward hβ ?_ (fun _ hw => gap_nonneg_on_ball hβ hs hw) hv) hu
  intro j hj
  rw [Nat.lt_one_iff.mp hj, moment, pow_zero, h1]

theorem gap_normal (hβ : 0 < β) (h1 : L 1 = 0)
    (hs : ∀ w : Spin N, 0 ≤ gap L β x w.val) : L (probe x.val) ≤ 0 := by
  have h := gap_inward hβ h1 hs (u := (-1:ℝ) • x.val) (by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
    norm_num)
  simpa only [probe_smul,map_smul,smul_eq_mul,neg_one_mul,neg_nonneg] using h

theorem gap_radial (hβ : 0 < β) (h1 : L 1 = 0)
    (hs : ∀ w : Spin N, 0 ≤ gap L β x w.val) (u : SpinSpace N) :
    L (probe u) = ⟪x.val,u⟫_ℝ * L (probe x.val) := by
  let v := u + (-⟪x.val,u⟫_ℝ) • x.val
  have hv : ⟪x.val,v⟫_ℝ = 0 := by
    unfold v
    rw [inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere x,one_pow,mul_one,add_neg_cancel]
  have he : L (probe v) = 0 := by
    refine le_antisymm ?_ (gap_inward hβ h1 hs hv.le)
    have h := gap_inward hβ h1 hs (u := (-1:ℝ) • v)
      (by rw [real_inner_smul_right,hv,mul_zero])
    simpa only [probe_smul,map_smul,smul_eq_mul,neg_one_mul,neg_nonneg] using h
  unfold v at he
  rw [probe_add,probe_smul,map_add,map_smul,smul_eq_mul,neg_mul,
    ← sub_eq_add_neg,sub_eq_zero] at he
  exact he

theorem gap_rigidity (hβ : 0 < β) (h1 : L 1 = 0)
    (hs : ∀ w : Spin N, 0 ≤ gap L β x w.val) (hx : L (probe x.val) = 0) : L = 0 := by
  have all_zero (k : ℕ) : ∀ u : SpinSpace N, moment L k u = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u
      by_cases hu : u = 0
      · subst u
        by_cases hk : k = 0
        · rw [hk,moment,pow_zero,h1]
        have hz : probe (0 : SpinSpace N) = 0 := by ext; simp [probe_apply]
        rw [moment,hz,zero_pow hk,map_zero]
      exact moment_zero_of_sign (fun v hv => moment_nonneg_of_inward hβ
        (fun j hj => ih j hj v) (fun _ hw => gap_nonneg_on_ball hβ hs hw) hv)
        (integral_moment_zero h1 k) (integral_inner_moment_zero hx k) u hu
  exact eq_zero_of_moments fun k u => all_zero k u.val

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
