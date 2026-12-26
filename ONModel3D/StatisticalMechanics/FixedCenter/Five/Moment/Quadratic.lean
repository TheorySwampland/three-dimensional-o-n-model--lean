module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Clip
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Observable

/-! The cap estimate is quadratic in its height. The approximation error
is uniform even at heights smaller than the polynomial scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Split MeasureTheory Set Polynomial

def capFactor (K : ℕ) := 2048 * (1+(K:ℝ)) ^ 4

theorem capFactor_ge (K : ℕ) : 1 ≤ capFactor K :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by simp))

private theorem cap_bound {K : ℕ} {P : ℝ[X]} {f : ℝ → ℝ} {G E : ℝ}
    (hP : P.natDegree ≤ K+K) (hf : ∀ a, f a ∈ Icc 0 G)
    (he : ∀ a ∈ Icc (0:ℝ) 1, |f a - a^2 * P.eval a| ≤ E) {a : ℝ} (ha : 0 ≤ a) :
    f a ≤ a^2 * capFactor K * G + (1 + capFactor K) * E := by
  have hE := (abs_nonneg _).trans (he 0 (left_mem_Icc.mpr zero_le_one))
  have hG := (hf a).1.trans (hf a).2
  have hK := capFactor_ge K
  rcases le_total a 1 with ha' | ha'
  · have hp (z) (hz : z ∈ Icc (0:ℝ) 1) : |z^2 * P.eval z| ≤ G + E := by
      have ht := abs_sub_abs_le_abs_sub (z^2 * P.eval z) (f z)
      rw [abs_sub_comm, abs_of_nonneg (hf z).1] at ht
      linarith only [he z hz, ht, (hf z).2]
    have hu : |P.eval a| ≤ capFactor K * (G + E) := cap_markov hP hp ⟨ha,ha'⟩
    have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (sq_nonneg a)
    have h₂ := mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans hK) hE)
      (pow_le_one₀ ha ha' (n := 2))
    linarith only [h₁,h₂,(le_abs_self _).trans (he a ⟨ha,ha'⟩)]
  exact (hf a).2.trans ((le_mul_of_one_le_left hG
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha') hK)).trans
    (le_add_of_nonneg_right (mul_nonneg (by linarith only [hK]) hE)))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {d : V → ℝ}

variable (h : Network u v J D) (s : E → ℝ) (hd : Box d) (i : V) (K : ℕ)
include h hd

theorem clipMass_le {a : ℝ} (ha : 0 ≤ a) :
    clipMass u v J s d i a ≤ a^2 * capFactor K * imbalance u v J s d i +
      (1 + capFactor K) * (tailMass u v J s d i K + decay D K * mass d (plus u v J s d)) := by
  obtain ⟨P,hP,hp⟩ := marginal h s d i K
  obtain ⟨Q,hQ,hq⟩ := cap_polynomial P
  refine cap_bound (hQ.trans hP) (clipMass_mem u v h.strength s hd i) ?_ ha
  intro z hz
  have ht := section_error h s (box_mem hd) i K
    (f := fun q => cap z (q i).val) (by exact (continuous_cap z).comp (by fun_prop))
    (fun q => cap_mem hz.1 (q i).property)
  rw [hp _ (continuous_cap z), hq _ hz] at ht
  exact ht

theorem clip_le {a : ℝ} (ha : 0 ≤ a) :
    clip u v J s d i (d i * a) ≤ a^2 * capFactor K * shift u v J s d i +
      (1 + capFactor K) * (tailAvg u v J s d i K + decay D K) := by
  have hm := mass_pos h.strength u v s d
  refine le_of_mul_le_mul_left ?_ hm
  rw [mass_clip u v h.strength s hd, mul_add, mul_left_comm _ (a^2 * capFactor K),
    mass_shift u v h.strength s hd, mul_left_comm _ (1 + capFactor K), mul_add _ _ (decay D K),
    mass_tail h s hd, mul_comm _ (decay D K)]
  refine (mul_le_mul_of_nonneg_left (clipMass_le h s hd i K ha) (hd.pos i).le).trans ?_
  rw [mul_add, mul_left_comm (d i) (a^2 * capFactor K)]
  have ht := tailMass_nonneg h s (box_mem hd) i K
  have hk := zero_le_one.trans (capFactor_ge K)
  exact add_le_add_right (mul_le_of_le_one_left (by unfold decay; positivity) (hd.small i)) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
