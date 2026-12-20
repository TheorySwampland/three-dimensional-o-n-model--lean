module

public import ONModel3D.StatisticalMechanics.CenterKernel.Filtration
public import ONModel3D.StatisticalMechanics.CenterKernel.Maximal

/-! Maximal oscillation of the posterior on a fixed interior interval,
center-kernel/rigid.md, lines 85–90 and center-kernel/latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison

open MeasureTheory

variable {N : ℕ+}

theorem oscillation (c : Comparison N) (hβ : 0 ≤ c.β) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b+1 ≤ c.L) {u : ℝ} (hu : 0 < u) :
    u^2 * (mass c.left c.right).real
      {σ | ∃ j ∈ Finset.Icc a b, u ≤ |c.posterior j σ - c.posterior a σ|} ≤
      c.value b - c.value a := by
  let k (n : ℕ) := min (a+n) b
  have hk : Monotone k := fun _ _ h => min_le_min (Nat.add_le_add_left h a) le_rfl
  have hlo (n) : a ≤ k n := le_min (Nat.le_add_right _ _) hab
  have hhi (n) : k n + 1 ≤ c.L := (Nat.succ_le_succ (min_le_right _ b)).trans hb
  let ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (SpinConfiguration N)) :=
    ⟨fun n => c.filtration (k n), fun _ _ h => c.filtration.mono (hk h),
      fun n => c.filtration.le (k n)⟩
  let f (n : ℕ) (σ : SpinConfiguration N) := c.posterior (k n) σ - c.posterior a σ
  have h₀ := c.valid hβ ha (by omega : a+1 ≤ c.L)
  have hv (n) := c.valid hβ (ha.trans (hlo n)) (hhi n)
  have h₂ (n) : MemLp (f n) 2 (mass c.left c.right) :=
    ((hv n).continuous.sub h₀.continuous).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hm : Martingale f ℱ (mass c.left c.right) := by
    refine martingale_of_setIntegral_eq_succ ?_ (fun n => (h₂ n).integrable (by norm_num)) ?_
    · intro n
      exact (c.adapted_posterior hβ (ha.trans (hlo n)) (hhi n)).sub
        ((c.adapted_posterior hβ ha (by omega)).mono (c.filtration.mono (hlo n)))
    · intro n s hs
      have hi (n) : IntegrableOn (c.posterior (k n)) s (mass c.left c.right) :=
        (hv n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have ha' : IntegrableOn (c.posterior a) s (mass c.left c.right) :=
        h₀.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      unfold f
      rw [integral_sub (hi n) ha', integral_sub (hi (n+1)) ha',
        c.integral_posterior hβ (ha.trans (hlo n)) (hk (Nat.le_succ n)) (hhi (n+1)) hs]
  refine le_trans ?_ ((maximal_sq hm h₂ (b-a) hu).trans_eq ?_)
  · refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
    rintro σ ⟨j, hj, h⟩
    obtain ⟨ha', hb'⟩ := Finset.mem_Icc.mp hj
    refine ⟨j-a, by omega, ?_⟩
    simpa only [f, show k (j-a) = j by unfold k; omega] using h
  · unfold f
    rw [show k (b-a) = b by unfold k; omega]
    exact h₀.increment (c.valid hβ (ha.trans hab) hb) (c.inner_mono hab)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison
end
