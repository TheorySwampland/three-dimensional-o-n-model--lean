module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Turn

/-! Every open set of momenta near the origin contains tangential angles at
which the rate of the diagonal twist symbol is controlled by the variances
of the two currents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F F₁ : Momentum → ℂ}

theorem face_wave (k : Momentum) : wave faceFrame.a (point k) =
      Complex.exp (((k 0 + k 1 : ℝ) : ℂ) * Complex.I) ∧
    wave faceFrame.b (point k) = Complex.exp (((k 2 : ℝ) : ℂ) * Complex.I) ∧
    wave faceFrame.normal.v (point k) = Complex.exp (((k 0 - k 1 : ℝ) : ℂ) * Complex.I) ∧
    wave faceHalf.mark (point k) = Complex.exp (((k 0 : ℝ) : ℂ) * Complex.I) :=
  ⟨wave_plus 0 1 k,wave_single 2 k,wave_minus 0 1 k,wave_single 0 k⟩

/-- The momentum at normal position `d` with tangential angles `p` and `z`. -/
def turned (p z d : ℝ) : Momentum := ![d,p - d,z]

theorem turned_opposite (p z d : ℝ) :
    Opposite 2 (turned p z d) ![d - Real.pi,p - d - Real.pi,z] :=
  ⟨rfl,fun m hm => by
    fin_cases m
    · exact .inr rfl
    · exact .inr rfl
    · exact absurd rfl hm⟩

theorem turned_mem {p z d : ℝ} (hz : 0 < z) (hz1 : z < 1) (hp1 : p ≤ 1) (hd : 0 < d)
    (hdp : d < p) : turned p z d ∈ interior zone ∧ turned p z d ≠ 0 ∧
      (![d - Real.pi,p - d - Real.pi,z] : Momentum) ∈ interior zone ∧
      (![d - Real.pi,p - d - Real.pi,z] : Momentum) ≠ 0 := by
  have h2 := Real.two_le_pi
  exact ⟨mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩),ne_zero_of_coord 2 hz.ne',
    mem_interior (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (abs_lt.mpr ⟨by linarith,by linarith⟩),ne_zero_of_coord 2 hz.ne'⟩

/-- The total variance of the two currents relative to the size of the set of momenta. -/
def load (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (V : Set Momentum) : ℝ :=
  (Ward.pairing β ν T T 0 0 0 + Ward.pairing β ν T T 1 1 0) / haar.real (point '' V) + 1

theorem current_rate (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    (hF : HasSymbol (twist β ν T T 0 0) 0 F) (hF₁ : HasSymbol (twist β ν T T 1 1) 0 F₁)
    {V : Set Momentum} (hV : IsOpen V) (hn : V.Nonempty) {τ : ℝ}
    (hs : ∀ k ∈ V, 0 < k 2 ∧ k 2 < 1 ∧ τ ≤ k 0 + k 1 ∧ k 0 + k 1 ≤ 1) :
    ∃ k ∈ V, ∀ {η d d' : ℝ}, η ≤ τ / 4 → 0 < d → d ≤ η → 0 < d' → d' ≤ η →
      (F (turned (k 0 + k 1) (k 2) d)).re - (F (turned (k 0 + k 1) (k 2) d')).re ≤
        24 * η / Real.sin (τ / 2) ^ 2 * load β ν T V := by
  have hd₀ := current_density hr hT hF
  have hd₁ := current_density hr hT hF₁
  let H (t : Torus) := currentDensity β ν T 0 F t + currentDensity β ν T 1 F₁ t
  have hH : Integrable H haar := hd₀.integrable.add hd₁.integrable
  have hpos : ∀ᵐ t ∂haar, 0 ≤ H t := by
    filter_upwards [ae_toZone] with t ht
    exact add_nonneg
      (current_nonneg hr hT (j := 1) (l := 2) (by decide) (by decide) (by decide) hF ht.1 ht.2)
      (current_nonneg hr hT (j := 0) (l := 2) (by decide) (by decide) (by decide) hF₁ ht.1 ht.2)
  have hm (M : ℕ) (u : Torus) : 0 ≤ mass faceFrame H M u := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpos] with t ht
    exact mul_nonneg (faceFrame.bump_nonneg M _) ht
  have hQ := isOpenMap_point V hV
  obtain ⟨_,⟨k,hk,rfl⟩,hl⟩ := exists_light hH hm hQ.measurableSet
    (hQ.measure_ne_zero haar (hn.image point))
  have hI : ∫ t, H t ∂haar = Ward.pairing β ν T T 0 0 0 + Ward.pairing β ν T T 1 1 0 := by
    rw [← hd₀.integral_eq,← hd₁.integral_eq]
    exact integral_add hd₀.integrable hd₁.integrable
  rw [hI] at hl
  refine ⟨k,hk,fun {η d d'} hη hd hdη hd' hdη' => ?_⟩
  obtain ⟨hz,hz1,hp,hp1⟩ := hs k hk
  let p := k 0 + k 1
  have hdp : d < p := by change d < k 0 + k 1; linarith
  have hdp' : d' < p := by change d' < k 0 + k 1; linarith
  obtain ⟨m1,m2,m3,m4⟩ := turned_mem hz hz1 hp1 hd hdp
  obtain ⟨n1,n2,n3,n4⟩ := turned_mem hz hz1 hp1 hd' hdp'
  have hc {q : Momentum} (hq : q ∈ interior zone) (hq0 : q ≠ 0) :
      ContinuousAt (currentDensity β ν T 0 F) (point q) :=
    density_continuousAt (pairing_symbol hF) hq hq0
  have hsin {e : ℝ} (he : 0 < e) (heη : e ≤ η) :
      Real.sin (τ / 2) ≤ |(wave faceFrame.normal.v (point (turned p (k 2) e))).im| := by
    rw [(face_wave _).2.2.1,Complex.exp_ofReal_mul_I_im]
    change _ ≤ |Real.sin (e - (p - e))|
    have h2 := Real.two_le_pi
    have h3 : Real.sin (τ / 2) ≤ Real.sin (p - e - e) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [show e - (p - e) = -(p - e - e) by ring,Real.sin_neg,abs_neg]
    exact h3.trans (le_abs_self _)
  have hσ : 0 < Real.sin (τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
  have ha (e : ℝ) : wave faceFrame.a (point (turned p (k 2) e)) = wave faceFrame.a (point k) := by
    rw [(face_wave _).1,(face_wave k).1]
    change Complex.exp (((e + (p - e) : ℝ) : ℂ) * _) = _
    rw [add_sub_cancel]
  have hb (e : ℝ) : wave faceFrame.b (point (turned p (k 2) e)) = wave faceFrame.b (point k) := by
    rw [(face_wave _).2.1,(face_wave k).2.1]
    rfl
  have hδ : ‖wave faceFrame.normal.v (point (turned p (k 2) d)) -
        wave faceFrame.normal.v (point (turned p (k 2) d'))‖ +
      ‖wave faceHalf.mark (point (turned p (k 2) d)) -
        wave faceHalf.mark (point (turned p (k 2) d'))‖ ≤ 3 * η := by
    rw [(face_wave _).2.2.1,(face_wave _).2.2.1,(face_wave _).2.2.2,(face_wave _).2.2.2]
    refine (add_le_add (norm_exp_sub_le _ _) (norm_exp_sub_le _ _)).trans ?_
    change |d - (p - d) - (d' - (p - d'))| + |d - d'| ≤ _
    have h1 : |d - d'| ≤ η := abs_le.mpr ⟨by linarith,by linarith⟩
    have h2 : |d - (p - d) - (d' - (p - d'))| ≤ 2 * η := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have hop (e : ℝ) : point ![e - Real.pi,p - e - Real.pi,k 2] =
      point (turned p (k 2) e) + faceHalf.shift := (turned_opposite p (k 2) e).point_eq
  have h := density_rate faceHalf hd₀.integrable (current_tame hr hT hF hF₁) hl
    (hc m1 m2) (hc n1 n2)
    (by have h := hc m3 m4; rwa [hop] at h) (by have h := hc n3 n4; rwa [hop] at h)
    (ha d) (hb d) (ha d') (hb d') hσ (hsin hd hdη) (hsin hd' hdη') hδ
  have hv {q : Momentum} (hq : q ∈ interior zone) :
      currentDensity β ν T 0 F (point q) = Ward.contact β ν T T 0 - (F q).re := by
    rw [currentDensity,toZone_point hq,Complex.sub_re,Complex.ofReal_re]
  rw [hv m1,hv n1] at h
  have h' := (neg_le_abs _).trans h
  have he : 8 * (3 * η) = 24 * η := by ring
  rw [he] at h'
  change _ ≤ 24 * η / Real.sin (τ / 2) ^ 2 * (_ / _ + 1)
  change (F (turned p (k 2) d)).re - (F (turned p (k 2) d')).re ≤ _
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
