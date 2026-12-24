module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Rate
import Mathlib.MeasureTheory.Integral.Prod

/-! The weighted tangential mass has the total mass as its mean over all
centers. Hence every set of positive measure contains a center where the
weighted masses stay bounded along a subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped ComplexConjugate Topology ENNReal

variable {F : Frame} {G H : Torus → ℝ} {u u' : Torus}

/-- The tangential mass of `H` near the angles of `u`. -/
def mass (F : Frame) (H : Torus → ℝ) (N : ℕ) (u : Torus) : ℝ := ∫ t, F.bump N (t - u) * H t ∂haar

theorem bump_comm (N : ℕ) (t u : Torus) : F.bump N (t - u) = F.bump N (u - t) := by
  have h (x : Site) : ‖1 + wave x (t - u)‖ = ‖1 + wave x (u - t)‖ := by
    rw [← neg_sub u t,wave_neg_right,← RCLike.norm_conj,map_add,map_one,Complex.conj_conj]
  rw [F.bump_eq,F.bump_eq,h,h]

theorem mass_integral (hH : Integrable H haar) (N : ℕ) :
    Integrable (mass F H N) haar ∧ ∫ u, mass F H N u ∂haar = ∫ t, H t ∂haar := by
  have hc : Continuous fun p : Torus × Torus => F.bump N (p.1 - p.2) :=
    (F.continuous_bump N).comp (continuous_fst.sub continuous_snd)
  obtain ⟨M,hM⟩ := (isCompact_range hc).isBounded.exists_norm_le
  have hi : Integrable (fun p : Torus × Torus => F.bump N (p.1 - p.2) * H p.1) (haar.prod haar) :=
    (hH.comp_fst haar).bdd_mul hc.aestronglyMeasurable
      (.of_forall fun p => hM _ (Set.mem_range_self p))
  refine ⟨hi.integral_prod_right,?_⟩
  unfold mass
  rw [← integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  simp only [bump_comm N t]
  rw [integral_mul_const,integral_sub_right_eq_self,F.integral_bump,one_mul]

theorem exists_light (hH : Integrable H haar) (h0 : ∀ N u, 0 ≤ mass F H N u) {Q : Set Torus}
    (hQ : MeasurableSet Q) (hp : haar Q ≠ 0) :
    ∃ u ∈ Q, ∃ᶠ N in atTop, mass F H N u ≤ (∫ t, H t ∂haar) / haar.real Q + 1 := by
  by_contra! hn
  have hq : 0 < haar.real Q := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hI : 0 ≤ ∫ t, H t ∂haar := by
    rw [← (mass_integral (F := F) hH 0).2]
    exact integral_nonneg (h0 0)
  let K := (∫ t, H t ∂haar) / haar.real Q + 1
  have hlow : ENNReal.ofReal K * haar Q ≤
      ∫⁻ u in Q, liminf (fun N => ENNReal.ofReal (mass F H N u)) atTop ∂haar := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hQ fun u hu => ?_
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hn u hu] with N hN
    exact ENNReal.ofReal_le_ofReal hN.le
  have hup : ∫⁻ u in Q, liminf (fun N => ENNReal.ofReal (mass F H N u)) atTop ∂haar ≤
      ENNReal.ofReal (∫ t, H t ∂haar) := by
    refine (lintegral_liminf_le' fun N =>
      (mass_integral hH N).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨N,hN⟩ := hb.exists
    refine hN.trans ((setLIntegral_le_lintegral _ _).trans_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (mass_integral hH N).1 (.of_forall (h0 N)),
      (mass_integral hH N).2]
  have hle := hlow.trans hup
  rw [← ofReal_measureReal (measure_ne_top _ _),← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff hI] at hle
  have he : K * haar.real Q = (∫ t, H t ∂haar) + haar.real Q := by
    unfold K
    field_simp
  linarith

/-- At angles where the masses do not blow up, the density is Lipschitz along the normal. -/
theorem density_rate (h : F.HalfPeriod) (hG : Integrable G haar) {B σ δ : ℝ} {u₀ : Torus}
    (hT : ∀ N u x, x = F.normal.v ∨ x = h.mark ∨ x = F.normal.v - h.mark →
      Tame (mass F H N u) (fun j => ∫ t, wave F.normal.v t ^ j *
        (wave x t * ((F.bump N (t - u) * G t : ℝ) : ℂ)) ∂haar))
    (hB : ∃ᶠ N in atTop, mass F H N u₀ ≤ B) (hu : ContinuousAt G u) (hu' : ContinuousAt G u')
    (hs : ContinuousAt G (u + h.shift)) (hs' : ContinuousAt G (u' + h.shift))
    (ha : wave F.a u = wave F.a u₀) (hb : wave F.b u = wave F.b u₀)
    (ha' : wave F.a u' = wave F.a u₀) (hb' : wave F.b u' = wave F.b u₀) (hσ : 0 < σ)
    (hi : σ ≤ |(wave F.normal.v u).im|) (hi' : σ ≤ |(wave F.normal.v u').im|)
    (hδ : ‖wave F.normal.v u - wave F.normal.v u'‖ + ‖wave h.mark u - wave h.mark u'‖ ≤ δ) :
    |G u - G u'| ≤ 8 * δ / σ ^ 2 * B := by
  have hδ0 : 0 ≤ δ := (by positivity : (0:ℝ) ≤ _ + _).trans hδ
  refine le_of_tendsto_of_frequently
    ((tendsto_marked h hG hu hs).sub (tendsto_marked h hG hu' hs')).abs ?_
  refine hB.mono fun N hN => ?_
  refine (marked_sub_le hG (hT N u) (ha'.trans ha.symm) (hb'.trans hb.symm) hσ hi hi' hδ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Eq.trans_le ?_ hN
  simp only [mass,F.bump_congr ha hb]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
