module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Overlap
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Two-window bounds and the removal of the collision cutoffs. The power needed for
the magnetic side is automatic from the same conformal field limit. On the insertion
side, the logarithmic estimate of the contact argument suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction QFTInfra.CFT
open Function (update)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
  {T : Insertion} {G : ScalarStressKernel 2 (Fin 2)}

/-- A condition on the insertion only. The two windows are concentrated at the
same physical point. All other tests may overlap. -/
def WardThinInsertion (T : Insertion) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
    ∀ i j : Fin n, i ≠ j → ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ (x : Point 2) (g h : SpinTest 2),
        WardCell d M x g → WardCell d M x h →
          |T n (update (update f i g) j h) (strain v)| ≤ ε * d^3

/-- The two-small-window estimate from the near and far regions of the contact integral. -/
def WardSmallInsertion (Δ : ℝ) (T : Insertion) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
    ∀ i j : Fin n, i ≠ j → ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ (x : Point 2) (g h : SpinTest 2),
        WardCell d M x g → WardCell d M x h →
          |T n (update (update f i g) j h) (strain v)| ≤
            C * d^(6-2*Δ) * (1 + |Real.log d|)

private theorem positive_power {p : ℝ} (hp : 0 < p) :
    Tendsto (fun d : ℝ => d^p) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow hp.ne'] using
    (Real.continuous_rpow_const hp.le).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto

theorem WardSmallInsertion.thin (hb : WardSmallInsertion Δ T) (hΔ : Δ < 3/2) :
    WardThinInsertion T := by
  intro n f hf v hv i j hij M hM ε hε
  obtain ⟨C, _, hbound⟩ := hb n f hf v hv i j hij M hM
  have hp : 0 < 3 - 2*Δ := by linarith
  have ht : Tendsto (fun d => C * (d^(3-2*Δ) + |Real.log d * d^(3-2*Δ)|))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [abs_zero, add_zero, mul_zero] using
      ((positive_power hp).add (tendsto_log_mul_rpow_nhdsGT_zero hp).abs).const_mul C
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  filter_upwards [hpos, hbound, ht.eventually_le_const hε] with d hd hb' he
  intro x g h hg hh
  refine (hb' x g h hg hh).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (pow_nonneg hd.le 3))
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hd.le _),
    show (6 - 2*Δ) = (3 - 2*Δ) + ((3 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add_natCast hd.ne']
  ring

/-- The magnetic side alone is smaller than the volume of one cell. -/
theorem WardMoments.thin_response (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) (hΔ : Δ < 1) {n : ℕ} (f : Fin n → SpinTest 2)
    (v : Fin 3 → RealTest) {i j : Fin n} (hij : i ≠ j)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ (x : Point 2) (g h : SpinTest 2),
      WardCell d M x g → WardCell d M x h →
        |wardResponse μ Δ v (update (update f i g) j h)| ≤ ε * d^3 := by
  obtain ⟨C, _, hC⟩ := hm.response_bound hk hc v f hij
  have hp : 0 < 2 - 2*Δ := by linarith
  have ht : Tendsto (fun d : ℝ => C * d^(2-2*Δ) * M^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((positive_power hp).const_mul C).mul_const (M^2)
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  filter_upwards [hpos, hsmall, ht.eventually_le_const hε] with d hd hd' he
  intro x g h hg hh
  refine (hC d M hd hd'.le hM x g h hg hh).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (pow_nonneg hd.le 3))
  rw [show (5 - 2*Δ) = (2 - 2*Δ) + ((3 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add_natCast hd.ne']
  ring

theorem WardThinInsertion.thin_error (ht : WardThinInsertion T)
    (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) (hΔ : Δ < 1) : WardThinError μ Δ T := by
  intro n f hf v hv i j hij M hM ε hε
  filter_upwards [ht n f hf v hv i j hij M hM _ (half_pos hε),
    hm.thin_response hk hc hΔ f v hij hM.le (half_pos hε)] with d hl hr
  intro x g h hg hh
  apply (abs_sub _ _).trans
  exact (add_le_add (hl x g h hg hh) (hr x g h hg hh)).trans_eq
    (by rw [← add_mul, add_halves])

theorem ward_iff_separated_and_thin (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) (hΔ : Δ < 1) (hT : IsStressInsertion G Δ B T) :
    Ward μ Δ T ↔ WardSeparated μ Δ T ∧ WardThinInsertion T := by
  constructor
  · intro hw
    refine ⟨fun n f hf _ v hv => ward_iff_response.mp hw n f hf v hv, ?_⟩
    intro n f hf v hv i j hij M hM ε hε
    filter_upwards [hm.thin_response hk hc hΔ f v hij hM.le hε] with d hd
    intro x g h hg hh
    rw [ward_iff_response.mp hw n _
      (compact_tests_update (compact_tests_update hf i hg.compact) j hh.compact) v hv]
    exact hd x g h hg hh
  · rintro ⟨hsep, ht⟩
    exact ward_of_separated_of_thin hm hT hsep (ht.thin_error hm hk hc hΔ)

/-- The near/far contact estimate is sufficient in the full magnetic range. -/
theorem ward_of_separated_of_small (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) (hΔ : Δ < 1) (hT : IsStressInsertion G Δ B T)
    (hsep : WardSeparated μ Δ T) (hb : WardSmallInsertion Δ T) : Ward μ Δ T :=
  (ward_iff_separated_and_thin hm hk hc hΔ hT).mpr ⟨hsep, hb.thin (by linarith)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
