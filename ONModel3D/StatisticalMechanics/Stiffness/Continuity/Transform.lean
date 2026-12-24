module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Layer
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Extract

/-! The peak integrals of a reflection positive density are Poisson
transforms of a finite measure on the unit interval. The measure depends on
the center only through its two tangential characters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsReflectionPositiveState)
open scoped ComplexConjugate Topology

abbrev Unit01 : Type := Set.Icc (0:ℝ) 1

/-- The Poisson transform of a moment measure. -/
theorem integral_disk_unit (m : FiniteMeasure Unit01) {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun s : Unit01 => disk (w * ((s:ℝ):ℂ))) (m : Measure Unit01) ∧
    HasSum (fun j : ℕ => w ^ j * ((∫ s, (s:ℝ) ^ j ∂(m : Measure Unit01) : ℝ) : ℂ))
      (∫ s : Unit01, (1 - w * ((s:ℝ):ℂ))⁻¹ ∂(m : Measure Unit01)) ∧
    ∫ s : Unit01, disk (w * ((s:ℝ):ℂ)) ∂(m : Measure Unit01) =
      (2 * ∫ s : Unit01, (1 - w * ((s:ℝ):ℂ))⁻¹ ∂(m : Measure Unit01)).re -
        ∫ s : Unit01, (s:ℝ) ^ 0 ∂(m : Measure Unit01) := by
  have hs (s : Unit01) : ‖((s:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg s.2.1]
    exact s.2.2
  have hn (s : Unit01) : ‖w * ((s:ℝ):ℂ)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hs s)).trans_lt hw
  have hc : Continuous fun s : Unit01 => ((s:ℝ):ℂ) :=
    Complex.continuous_ofReal.comp continuous_subtypeVal
  have hr : Continuous fun s : Unit01 => 2 * (1 - w * ((s:ℝ):ℂ))⁻¹ :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul hc)).inv₀
      fun s => one_sub_ne_zero (hn s))
  have hi : Integrable (fun s : Unit01 => 2 * (1 - w * ((s:ℝ):ℂ))⁻¹) (m : Measure Unit01) :=
    hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (s : Unit01) : disk (w * ((s:ℝ):ℂ)) = (2 * (1 - w * ((s:ℝ):ℂ))⁻¹).re - 1 := by
    rw [disk,Complex.sub_re,Complex.one_re]
  refine ⟨?_,?_,?_⟩
  · simp only [he]
    exact hi.re.sub (integrable_const 1)
  · have h := hasSum_integral_series (m := (m : Measure Unit01)) hc.aestronglyMeasurable hs
      (integrable_const (1:ℂ)) (q := fun j => w ^ j)
      (by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw)
    simp only [mul_one] at h
    have hv : (∫ s : Unit01, ∑' j : ℕ, w ^ j * ((s:ℝ):ℂ) ^ j ∂(m : Measure Unit01)) =
        ∫ s : Unit01, (1 - w * ((s:ℝ):ℂ))⁻¹ ∂(m : Measure Unit01) :=
      integral_congr_ae (.of_forall fun s => by
        dsimp only
        simp only [← mul_pow]
        exact tsum_pow_eq (hn s))
    rw [hv] at h
    simp only [← integral_complex_ofReal,Complex.ofReal_pow]
    exact h
  · simp only [he]
    refine (integral_sub hi.re (integrable_const 1)).trans ?_
    simp only [pow_zero]
    congr 1
    rw [← integral_const_mul]
    exact integral_re hi

namespace Frame

variable {F : Frame} {u u' : Torus}

theorem bump_congr (ha : wave F.a u' = wave F.a u) (hb : wave F.b u' = wave F.b u) (N : ℕ)
    (t : Torus) : F.bump N (t - u') = F.bump N (t - u) := by
  simp only [bump_eq,wave_sub_right,ha,hb]

theorem peak_sub (N : ℕ) (t u : Torus) : F.peak N (t - u) =
    disk (radius N * conj (wave F.normal.v u) * wave F.normal.v t) * F.bump N (t - u) := by
  rw [peak,wave_sub_right]
  congr 2
  ring

end Frame

theorem norm_center (N : ℕ) (x : Site) (u : Torus) :
    ‖(radius N : ℂ) * conj (wave x u)‖ < 1 := by
  rw [norm_mul,RCLike.norm_conj,norm_wave,mul_one]
  exact norm_radius N

/-- One measure represents the peak integrals along a normal line. -/
theorem peak_transform {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsFiniteMeasure μ] {F : Frame} {c : Site → ℝ} {G : Torus → ℝ}
    {X : Site → Configuration S → ℝ} (hμ : IsReflectionPositiveState μ)
    (h : Coupled F μ c 0 X X) (hG : Density c G) (N : ℕ) (u : Torus) :
    ∃ m : FiniteMeasure Unit01, ∀ u' : Torus, wave F.a u' = wave F.a u → wave F.b u' = wave F.b u →
      ∫ t, F.peak N (t - u') * G t ∂haar =
        ∫ s : Unit01, disk (radius N * conj (wave F.normal.v u') * ((s:ℝ):ℂ))
          ∂(m : Measure Unit01) := by
  obtain ⟨m,hm⟩ := layer_moments hμ h hG N u
  refine ⟨m,fun u' ha hb => ?_⟩
  have hi : Integrable (fun t => F.bump N (t - u) * G t) haar :=
    hG.integrable_mul ((F.continuous_bump N).comp (continuous_id.sub continuous_const))
  have hw := norm_center N F.normal.v u'
  have h1 := hasSum_resolvent (v := F.normal.v) hi.ofReal hw
  have h2 := integral_disk_unit m hw
  simp only [F.peak_sub,F.bump_congr ha hb,mul_assoc (disk _)]
  rw [(integral_disk hi hw).2,h2.2.2]
  have h0 := hm 0
  simp only [pow_zero,one_mul] at h0 ⊢
  rw [integral_complex_ofReal] at h0
  congr 1
  · refine congrArg (fun z : ℂ => (2 * z).re) (h1.unique ?_)
    refine h2.2.1.congr_fun fun j => ?_
    exact congrArg _ (hm j)
  · exact_mod_cast h0

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
