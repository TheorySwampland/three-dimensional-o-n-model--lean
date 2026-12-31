module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Row
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Envelope
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Inner

/-! A peak for actual exterior norms. The speed of decay for fixed i
may depend on i. A positive lower bound in the opposite order of limits
is required only at sufficiently large fixed dyadic multiples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter
open scoped Topology

variable {ν : State} {s n : ℕ → ℕ} {X : ℕ → C(SpinConfiguration 2, ℝ)}
  {R U B c C ρ : ℝ}

def dyadic (ν : State) (s : ℕ → ℕ) (X : ℕ → C(SpinConfiguration 2, ℝ)) (i j : ℕ) :=
  D ν (X i) ((2:ℝ)^j*s i)

theorem dyadic_nonneg (ν : State) (s : ℕ → ℕ) (X : ℕ → C(SpinConfiguration 2, ℝ))
    (i j : ℕ) : 0 ≤ dyadic ν s X i j := norm_nonneg _

theorem dyadic_anti (ν : State) (s : ℕ → ℕ) (X : ℕ → C(SpinConfiguration 2, ℝ)) (i : ℕ) :
    Antitone (dyadic ν s X i) := row_anti ν (s i) (X i)

theorem peak_of_large (hR : 1 < R) (hC : ∀ i, ‖vec ν (X i)‖ ≤ C)
    (hd : ∀ i, Tendsto (fun j => R^j * dyadic ν s X i j) atTop (𝓝 0))
    (hl : Orbit.Large (dyadic ν s X) R) :
    ∃ n, Orbit.Peak (dyadic ν s X) R n :=
  Orbit.exists_peak hR (dyadic_nonneg ν s X) (dyadic_anti ν s X)
    (fun i => (D_le ν (X i) _).trans (hC i)) hd hl

theorem peak (hR : 1 < R) (hU : R < U) (hB : 0 < B) (hBR : B < R)
    (hC : ∀ i, ‖vec ν (X i)‖ ≤ C)
    (hd : ∀ i, ∃ A : ℝ, ∀ᶠ j in atTop, U^j * dyadic ν s X i j ≤ A)
    (hc : 0 < c)
    (hl : ∀ᶠ j in atTop, ∀ᶠ i in atTop, c ≤ B^j * dyadic ν s X i j) :
    ∃ n, Orbit.Peak (dyadic ν s X) R n := by
  refine peak_of_large hR hC
    (Orbit.fixed_decay (zero_lt_one.trans hR) hU (dyadic_nonneg ν s X) hd) ?_
  intro x
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hB).mpr hBR)
  obtain ⟨j,hj,hj'⟩ := (hl.and (ht.eventually (eventually_gt_atTop (x/c)))).exists
  refine ⟨j,?_⟩
  filter_upwards [hj] with i hi
  refine ((div_lt_iff₀ hc).mp hj').trans_le
    ((mul_le_mul_of_nonneg_left hi (pow_nonneg (div_nonneg (hB.trans hBR).le hB.le) _)).trans_eq ?_)
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')]

theorem dyadic_height (ν : State) (s : ℕ → ℕ) (X : ℕ → C(SpinConfiguration 2, ℝ))
    (ρ : ℝ) (i j : ℕ) : ((2:ℝ)^j*s i)^ρ * D ν (X i) ((2:ℝ)^j*s i) =
      (s i:ℝ)^ρ * (((2:ℝ)^ρ)^j * dyadic ν s X i j) := by
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (j:ℝ) ρ,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm _ ((s i:ℝ)^ρ), mul_assoc]
  rfl

theorem peak_envelope (h : Orbit.Peak (dyadic ν s X) ((2:ℝ)^ρ) n) (hρ : 0 ≤ ρ)
    {i : ℕ} (hs : 0 < s i) {r : ℝ} (hr : s i ≤ r) :
    r^ρ * D ν (X i) r ≤ (2:ℝ)^ρ *
      (((2:ℝ)^(n i)*s i)^ρ * dyadic ν s X i (n i)) := by
  obtain ⟨k,hk⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
    (Nat.cast_pos.mpr hs : (0:ℝ) < s i)).eventually (eventually_ge_atTop r)).exists
  refine envelope hρ hs (k := k) ?_ hr hk
  intro j _
  unfold dyadic
  rw [dyadic_height,dyadic_height]
  exact mul_le_mul_of_nonneg_left (h.maximum _ _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
