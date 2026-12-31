module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Component

/-! A secant inequality for the reciprocal spectrum.

A Poisson kernel has affine reciprocal in the cosine variable. Its weighted harmonic mean
is the infimum of quadratic expressions linear in the two endpoint values. Each such
expression survives integration over the common reflection measure, and then removal of
the approximate identity. This gives the two-moment comparison without choosing a
limiting measure in the field parameter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter MeasureTheory Stiffness Stiffness.Continuity
open QFTInfra.LatticeMaximalCorrelation (Configuration IsReflectionPositiveState)
open scoped ComplexConjugate Topology

private theorem weighted_inverse {d e f u t : ℝ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (ha : e = (1 - t) * d + t * f) (b : ℝ) :
    (1 - t) * (u / e) ≤ (1 - t * b) ^ 2 * (u / d) + t * (1 - t) * b ^ 2 * (u / f) := by
  have hp : 0 ≤ t * u * ((1 - t * b) * f - (1 - t) * b * d) ^ 2 :=
    mul_nonneg (mul_nonneg ht hu) (sq_nonneg _)
  field_simp
  rw [ha]
  linarith only [hp]

private theorem disk_chord {r t : ℝ} {z y w : ℂ} (hr : 0 ≤ r) (hr' : r < 1)
    (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (ht : 0 ≤ t) (ha : y.re = (1 - t) * z.re + t * w.re) (b : ℝ) :
    (1 - t) * disk (r * y) ≤
      (1 - t * b) ^ 2 * disk (r * z) + t * (1 - t) * b ^ 2 * disk (r * w) := by
  have hpos (v : ℂ) (hv : ‖v‖ = 1) : 0 < 1 - 2 * (r * v.re) + r ^ 2 := by
    have h1 := disk_denominator_pos (w := r * v) (by rwa [norm_real_mul hr hv])
    rwa [norm_real_mul hr hv,Complex.re_ofReal_mul] at h1
  rw [disk_mul hr hr' hy,disk_mul hr hr' hz,disk_mul hr hr' hw]
  exact weighted_inverse (hpos z hz) (hpos y hy) (hpos w hw) (by nlinarith) ht
    (by rw [ha]; ring) b

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
  {F : Frame} {c : Site → ℝ} {G : Torus → ℝ} {X : Site → Configuration S → ℝ}
  {u v w : Torus} {t : ℝ}

theorem density_chord (hμ : IsReflectionPositiveState μ) (h : Coupled F μ c 0 X X)
    (hG : Density c G) (hF : ∀ x, F.Trivial x → x = 0)
    (hu : ContinuousAt G u) (hv : ContinuousAt G v) (hw : ContinuousAt G w)
    (hva : wave F.a v = wave F.a u) (hvb : wave F.b v = wave F.b u)
    (hwa : wave F.a w = wave F.a u) (hwb : wave F.b w = wave F.b u)
    (ht : 0 ≤ t) (ha : (wave F.normal.v v).re =
      (1 - t) * (wave F.normal.v u).re + t * (wave F.normal.v w).re) (b : ℝ) :
    (1 - t) * G v ≤ (1 - t * b) ^ 2 * G u + t * (1 - t) * b ^ 2 * G w := by
  have h₀ := Frame.tendsto_single hF hG.integrable hu
  have h₁ := Frame.tendsto_single hF hG.integrable hv
  have h₂ := Frame.tendsto_single hF hG.integrable hw
  refine le_of_tendsto_of_tendsto' (h₁.const_mul _)
    ((h₀.const_mul _).add (h₂.const_mul _)) fun n => ?_
  obtain ⟨m,hm⟩ := peak_transform hμ h hG n u
  have hi (y : Torus) := (integral_disk_unit m (norm_center n F.normal.v y)).1
  have hn (y : Torus) : ‖conj (wave F.normal.v y)‖ = 1 := by rw [RCLike.norm_conj,norm_wave]
  rw [hm v hva hvb,hm u rfl rfl,hm w hwa hwb,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add ((hi u).const_mul _) ((hi w).const_mul _)]
  refine integral_mono ((hi v).const_mul _)
    (((hi u).const_mul _).add ((hi w).const_mul _)) fun s => ?_
  dsimp only
  simp only [disk_scaled]
  obtain ⟨h0,h1⟩ := scaled_radius n s
  exact disk_chord h0 h1 (hn u) (hn v) (hn w) ht (by simpa only [Complex.conj_re]) b

/-- A three-point comparison along the second spatial axis, including the origin.
The spectrum at positive field is continuous on the whole cube. -/
theorem spin_chord {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {a : SpinSpace N}
    {Q : Momentum → ℂ} (hr : IsReflectionPositiveState ν.toMeasure)
    (hQ : HasSymbol (spinKernel ν a a) 0 Q) (hc : Continuous Q)
    {r s : ℝ} (hr' : |r| < Real.pi) (hs : |s| < Real.pi) (ht : 0 ≤ t)
    (ha : 1 - Real.cos r = t * (1 - Real.cos s)) (b : ℝ) :
    (1 - t) * (Q ![0,r,0]).re ≤
      (1 - t * b) ^ 2 * (Q 0).re + t * (1 - t) * b ^ 2 * (Q ![0,s,0]).re := by
  let E := Frame.axis 1 0 2 (by decide) (by decide) (by decide)
  have hE := Frame.axis_single 1 0 2 (by decide) (by decide) (by decide)
  have hcoupled := coupled_layer E hr (Set.finite_singleton 0)
    (fun y hy => by rw [Set.mem_singleton_iff.mp hy,map_zero]) (component_local ν a)
  have hG := autocov_density hr (component_local ν a) (by rwa [component_autocov hr] :
    HasSymbol (autocov ν.toMeasure (component a)) 0 Q)
  have hp (k : Momentum) (hk : k ∈ interior zone) :
      ContinuousAt (fun x => (Q (toZone x)).re) (point k) :=
    Complex.continuous_re.continuousAt.comp (hc.continuousAt.comp (continuousAt_toZone hk))
  have h0 : (0 : Momentum) ∈ interior zone := by
    rw [interior_zone]
    exact fun _ => ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩
  have hv := mem_interior (by simp [Real.pi_pos] : |(0 : ℝ)| < Real.pi) hr'
    (by simp [Real.pi_pos] : |(0 : ℝ)| < Real.pi)
  have hw := mem_interior (by simp [Real.pi_pos] : |(0 : ℝ)| < Real.pi) hs
    (by simp [Real.pi_pos] : |(0 : ℝ)| < Real.pi)
  have ha₀ (q : ℝ) : wave E.a (point ![0,q,0]) = wave E.a (point 0) := by
    change wave (Pi.single 0 1) _ = wave (Pi.single 0 1) _
    rw [wave_single,wave_single]
    rfl
  have hb₀ (q : ℝ) : wave E.b (point ![0,q,0]) = wave E.b (point 0) := by
    change wave (Pi.single 2 1) _ = wave (Pi.single 2 1) _
    rw [wave_single,wave_single]
    rfl
  have hcos (k : Momentum) : (wave E.normal.v (point k)).re = Real.cos (k 1) := by
    change (wave (Pi.single 1 1) _).re = _
    rw [wave_single,Complex.exp_ofReal_mul_I_re]
  have h1 := density_chord hr hcoupled hG hE (hp _ h0) (hp _ hv) (hp _ hw)
    (ha₀ r) (hb₀ r) (ha₀ s) (hb₀ s) ht (by
      rw [hcos,hcos,hcos]
      change Real.cos r = (1 - t) * Real.cos 0 + t * Real.cos s
      rw [Real.cos_zero]
      linarith only [ha]) b
  rwa [density_point h0,density_point hv,density_point hw] at h1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
