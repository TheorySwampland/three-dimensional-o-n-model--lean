module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Parity

/-! Integrating the three coordinates against the untouched Gibbs factor.
After dividing by the pairing multiplicities the remaining moments only
depend on the total numbers of paired slots at the vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open MeasureTheory LeeYang PhaseDiagram
open Stiffness.Spectator (axisRead discRead half halves half_pos half_ne_top
  measurable_axisRead lintegral_pair even)
open FixedCenter.Large.Plane (place place_other)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def factor (σ : V → Spin N) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (exterior A σ))

theorem measurable_factor : Measurable (factor A) :=
  (continuous_exterior A).rexp.measurable.ennreal_ofReal

def radial (m : V → ℕ) : ℝ≥0∞ :=
  ∫⁻ σ, factor A σ * discRead A.j A.k m σ ∂prior V N

theorem radial_three (i j k : V → ℕ) :
    ∫⁻ σ, factor A σ * (axisRead A.i i σ * axisRead A.j j σ * axisRead A.k k σ) ∂prior V N =
      radial A (i + j + k) := by
  let F (σ : V → Spin N) := factor A σ * axisRead A.k k σ
  have hF : Measurable F := (measurable_factor A).mul (measurable_axisRead _)
  have hf (σ x) : F (place A.ij σ x) = F σ := by
    have h : exterior A (place A.ij σ x) = exterior A σ :=
      exterior_congr A (fun y c hi hj _ => place_other A.ij σ x y c hi hj)
    simp only [F, factor, h, axisRead, place_other A.ij σ x _ A.k A.ik.symm A.jk.symm]
  have hg (σ x) : factor A (place A.jk σ x) = factor A σ := by
    unfold factor
    rw [exterior_congr A (fun y c _ hj hk => place_other A.jk σ x y c hj hk)]
  have hi := lintegral_pair A.ij hF hf i j
  have hj := lintegral_pair A.ij hF hf 0 (i + j)
  have hk := lintegral_pair A.jk (measurable_factor A) hg (i + j) k
  have h0 (σ : V → Spin N) : axisRead A.i 0 σ = 1 := by simp [axisRead, half]
  simp only [h0, one_mul, zero_add] at hj
  rw [radial, ← hk]
  refine Eq.trans (lintegral_congr ?_) (hi.trans (hj.symm.trans (lintegral_congr ?_)))
  · intro σ
    unfold F
    ring
  · intro σ
    unfold F
    ring

def normalized (q : Degree V) (σ : V → Spin N) : ℝ≥0∞ :=
  ∏ s, ENNReal.ofReal ((σ s.2).val (color A s.1) ^ 2) ^ q s * (half (q s))⁻¹

theorem normalized_eq (q : Degree V) (σ : V → Spin N) :
    normalized A q σ = axisRead A.i (fun x => q (0,x)) σ *
      axisRead A.j (fun x => q (1,x)) σ * axisRead A.k (fun x => q (2,x)) σ := by
  simp [normalized, Fintype.prod_prod_type, Fin.prod_univ_three, axisRead, color]

theorem normalized_mul (q : Degree V) (σ : V → Spin N) :
    halves q * normalized A q σ = ENNReal.ofReal (monomial A (q + q) σ) := by
  have hp (s : Slot V) : 0 ≤ (σ s.2).val (color A s.1) ^ (q + q) s := by
    rw [Pi.add_apply, pow_add]
    exact mul_self_nonneg _
  rw [halves, normalized, ← Finset.prod_mul_distrib, monomial,
    ENNReal.ofReal_prod_of_nonneg (fun s _ => hp s)]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [mul_left_comm, ENNReal.mul_inv_cancel (half_pos _) (half_ne_top _), mul_one, Pi.add_apply,
    ← two_mul, pow_mul, ENNReal.ofReal_pow (sq_nonneg _)]

theorem initial_double (q : Degree V) :
    ENNReal.ofReal (initial A (q + q)) = halves q * radial A (group q) := by
  have hc : Continuous (fun σ => monomial A (q + q) σ * Real.exp (exterior A σ)) :=
    (continuous_monomial A (q + q)).mul (continuous_exterior A).rexp
  have hp (σ : V → Spin N) : 0 ≤ monomial A (q + q) σ := by
    rw [monomial_add]
    exact mul_self_nonneg _
  have hg : group q = (fun x => q (0,x)) + (fun x => q (1,x)) + fun x => q (2,x) := by
    funext x
    simp [group, Fin.sum_univ_three]
  rw [initial, ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun σ => mul_nonneg (hp σ) (Real.exp_pos _).le), hg, ← radial_three]
  have hm : Measurable fun σ : V → Spin N =>
      factor A σ * (axisRead A.i (fun x => q (0,x)) σ * axisRead A.j (fun x => q (1,x)) σ *
        axisRead A.k (fun x => q (2,x)) σ) :=
    (measurable_factor A).mul (((measurable_axisRead _).mul (measurable_axisRead _)).mul
      (measurable_axisRead _))
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun σ => ?_
  rw [ENNReal.ofReal_mul (hp σ), ← normalized_mul, ← normalized_eq]
  unfold factor
  ring

theorem initial_eq (m : Degree V) :
    ENNReal.ofReal (initial A m) = even (fun q => radial A (group q)) m := by
  rcases even_or_odd m with ⟨q, rfl⟩ | ⟨s, hs⟩
  · rw [initial_double, even, tsum_eq_single q]
    · simp
    · intro r hr
      refine ite_eq_right (fun he => hr ?_)
      funext x
      have := congrFun he x
      simp only [Pi.add_apply] at this
      omega
  · rw [initial_odd A m s hs, ENNReal.ofReal_zero, even]
    exact (tsum_eq_zero_iff.mpr fun q => ite_eq_right fun he =>
      (Nat.not_even_iff_odd.mpr hs) ⟨q s, congrFun he s⟩).symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
