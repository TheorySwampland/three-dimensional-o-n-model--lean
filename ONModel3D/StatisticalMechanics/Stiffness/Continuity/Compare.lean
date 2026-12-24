module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Transform
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Extract

/-! Monotonicity of a reflection positive density in the normal angle at
fixed tangential angles. The density grows with the cosine of the angle,
and it decreases once multiplied by one minus the cosine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsReflectionPositiveState)
open scoped ComplexConjugate Topology

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
  {F : Frame} {c : Site → ℝ} {G : Torus → ℝ} {X : Site → Configuration S → ℝ} {u u' : Torus}
  (hμ : IsReflectionPositiveState μ) (h : Coupled F μ c 0 X X) (hG : Density c G)

theorem scaled_radius (N : ℕ) (s : Unit01) :
    0 ≤ radius N * (s:ℝ) ∧ radius N * (s:ℝ) < 1 :=
  ⟨mul_nonneg (radius_nonneg N) s.2.1,
    (mul_le_of_le_one_right (radius_nonneg N) s.2.2).trans_lt (radius_lt_one N)⟩

theorem disk_scaled (N : ℕ) (s : Unit01) (z : ℂ) :
    disk (radius N * z * ((s:ℝ):ℂ)) = disk (((radius N * (s:ℝ) : ℝ) : ℂ) * z) := by
  rw [Complex.ofReal_mul]
  congr 1
  ring

include hμ h hG

theorem peak_nonneg (N : ℕ) (u : Torus) : 0 ≤ ∫ t, F.peak N (t - u) * G t ∂haar := by
  obtain ⟨m,hm⟩ := peak_transform hμ h hG N u
  rw [hm u rfl rfl]
  refine integral_nonneg fun s => ?_
  dsimp only
  rw [disk_scaled]
  obtain ⟨h0,h1⟩ := scaled_radius N s
  refine disk_nonneg ?_
  rwa [norm_real_mul h0 (by rw [RCLike.norm_conj,norm_wave])]

theorem peak_compare (ha : wave F.a u' = wave F.a u) (hb : wave F.b u' = wave F.b u)
    (hv : (wave F.normal.v u').re ≤ (wave F.normal.v u).re) (N : ℕ) :
    ∫ t, F.peak N (t - u') * G t ∂haar ≤ ∫ t, F.peak N (t - u) * G t ∂haar ∧
    (1 - (wave F.normal.v u).re) * ∫ t, F.peak N (t - u) * G t ∂haar ≤
      (1 - (wave F.normal.v u').re) * ∫ t, F.peak N (t - u') * G t ∂haar := by
  obtain ⟨m,hm⟩ := peak_transform hμ h hG N u
  rw [hm u rfl rfl,hm u' ha hb]
  have hi (w : Torus) := (integral_disk_unit m (norm_center N F.normal.v w)).1
  have hn (w : Torus) : ‖conj (wave F.normal.v w)‖ = 1 := by rw [RCLike.norm_conj,norm_wave]
  constructor
  · refine integral_mono (hi u') (hi u) fun s => ?_
    obtain ⟨h0,h1⟩ := scaled_radius N s
    dsimp only
    rw [disk_scaled,disk_scaled]
    exact disk_mono h0 h1 (hn u) (hn u') (by rwa [Complex.conj_re,Complex.conj_re])
  · rw [← integral_const_mul,← integral_const_mul]
    refine integral_mono ((hi u).const_mul _) ((hi u').const_mul _) fun s => ?_
    obtain ⟨h0,h1⟩ := scaled_radius N s
    dsimp only
    rw [disk_scaled,disk_scaled]
    simpa only [Complex.conj_re] using
      disk_weighted h0 h1 (hn u) (hn u') (by rwa [Complex.conj_re,Complex.conj_re])

theorem density_nonneg (hF : ∀ t, F.Trivial t → t = 0) (hu : ContinuousAt G u) : 0 ≤ G u :=
  ge_of_tendsto' (Frame.tendsto_single hF hG.integrable hu) fun N => peak_nonneg hμ h hG N u

/-- Comparison along a normal line of a frame that separates points. -/
theorem density_compare (hF : ∀ t, F.Trivial t → t = 0) (hu : ContinuousAt G u)
    (hu' : ContinuousAt G u') (ha : wave F.a u' = wave F.a u) (hb : wave F.b u' = wave F.b u)
    (hv : (wave F.normal.v u').re ≤ (wave F.normal.v u).re) :
    G u' ≤ G u ∧ (1 - (wave F.normal.v u).re) * G u ≤ (1 - (wave F.normal.v u').re) * G u' := by
  have h1 := Frame.tendsto_single hF hG.integrable hu
  have h2 := Frame.tendsto_single hF hG.integrable hu'
  exact ⟨le_of_tendsto_of_tendsto' h2 h1 fun N => (peak_compare hμ h hG ha hb hv N).1,
    le_of_tendsto_of_tendsto' (h1.const_mul _) (h2.const_mul _)
      fun N => (peak_compare hμ h hG ha hb hv N).2⟩

/-- With one common period only the sum over the period is compared. -/
theorem density_compare_double (hF : F.HalfPeriod) (hu : ContinuousAt G u)
    (hs : ContinuousAt G (u + hF.shift)) (hu' : ContinuousAt G u')
    (hs' : ContinuousAt G (u' + hF.shift)) (ha : wave F.a u' = wave F.a u)
    (hb : wave F.b u' = wave F.b u) (hv : (wave F.normal.v u').re ≤ (wave F.normal.v u).re) :
    G u' + G (u' + hF.shift) ≤ G u + G (u + hF.shift) := by
  have h1 := hF.tendsto_double hG.integrable hu hs
  have h2 := hF.tendsto_double hG.integrable hu' hs'
  linarith [le_of_tendsto_of_tendsto' h2 h1 fun N => (peak_compare hμ h hG ha hb hv N).1]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
