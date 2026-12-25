module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Orbit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Layer

/-! The covariances of finitely many local observables satisfy the kernel
bounds of the transverse sums. The near price at one distance decays with the
inverse distance by continuity/prediction.md (1), and second differences gain
the square of the distance, reconnect/prefix.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory QFTInfra QFTInfra.LatticeMaximalCorrelation
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
  (Family Cap Direction Estimate Rate)
open Infrared (step)
open Radial (rad)

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {ι : Type*} {T : ι → Configuration S → ℝ} {F G : Configuration S → ℝ} {r d : ℕ} {M K : ℝ}

/-- The covariance of two observables at a displacement. -/
def lag (μ : Measure (Configuration S)) (F G : Configuration S → ℝ) (x : Site) : ℝ :=
  covariance F (LatticeMaximalCorrelation.shift x G) μ

omit [MeasurableSpace S] in
theorem orbit_zero (c : ι) : Orbit T 0 (T c) :=
  ⟨c,.refl _,fun _ => 1,fun _ => .inl rfl,by
    rw [shift_zero]
    funext σ
    change T c σ = T c _
    congr 1
    funext y
    change σ y = σ (motion _ _ y)
    congr 1
    funext k
    simp [motion]⟩

omit [MeasurableSpace S] in
theorem orbit_shift (c : ι) (x : Site) : Orbit T x (LatticeMaximalCorrelation.shift x (T c)) := by
  obtain ⟨b,e,ε,hε,h⟩ := orbit_zero (T := T) c
  exact ⟨b,e,ε,hε,by rw [shift_zero] at h; rw [← h]⟩

theorem lag_shift (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (a b : Site) : covariance (LatticeMaximalCorrelation.shift a F)
      (LatticeMaximalCorrelation.shift b G) μ = lag μ F G (b-a) := by
  rw [lag,← cov_shift hμ a hF (mem_shift hμ (b-a) hG),shift_shift]
  congr 2
  abel

theorem dist_rad (x : Site) : dist (0:Site) x = rad x := by
  rw [dist_comm,dist_zero_right]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun k => ?_
    rw [Int.norm_eq_abs]
    exact Radial.abs_le_rad x k
  · obtain ⟨k,hk⟩ := Radial.exists_rad x
    rw [← hk]
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm x k)
    rw [Int.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs]

theorem lag_second (hμ : IsReflectionPositiveState μ) [IsProbabilityMeasure μ]
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (e x : Site) :
    covariance (incr e F) (LatticeMaximalCorrelation.shift x (incr e G)) μ =
      -(lag μ F G (x+e) - 2 * lag μ F G x + lag μ F G (x-e)) := by
  have h1 := mem_shift hμ e hF
  have h2 (y : Site) := mem_shift hμ y hG
  have h3 : LatticeMaximalCorrelation.shift x (incr e G) =
      LatticeMaximalCorrelation.shift (x+e) G - LatticeMaximalCorrelation.shift x G := by
    rw [incr,shift_sub,shift_shift]
  rw [h3,incr,covariance_sub_left h1 hF ((h2 _).sub (h2 _)),
    covariance_sub_right h1 (h2 _) (h2 _),covariance_sub_right hF (h2 _) (h2 _),
    lag_shift hμ hF hG,lag_shift hμ hF hG]
  simp only [add_sub_cancel_right,lag]
  ring

/-- All kernel bounds with one constant, reconnect/prefix.md (5). -/
theorem orbit_far [IsProbabilityMeasure μ] (hK : 0 < K) (he : Estimate S K)
    (h : Family μ r (Orbit T)) (hd : 0 < d) (hr : 2*r ≤ d) (hM : 0 ≤ M)
    (hc : Cap μ (Orbit T) d M) {b c : ι}
    (heven : ∀ x, lag μ (T b) (T c) (Function.update x 0 (-x 0)) = lag μ (T b) (T c) x) :
    Far (lag μ (T b) (T c)) (1024 * K * M * d) d := by
  have hR : Rate μ (Orbit T) d (K*M) := he h hr hd hM hc
  have hμ := h.reflection
  have hb := (h.localize (orbit_zero (T := T) b)).memLp
  have hg := (h.localize (orbit_zero (T := T) c)).memLp
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨by positivity,hd,heven,fun x hx => ?_,fun x k hx => ?_⟩
  · have hx0 : (0:ℝ) < rad x := by exact_mod_cast hd.trans_le hx
    have h1 := (hR (rad x) hx).distance h (hr.trans hx) (by positivity) (orbit_zero b)
      (orbit_shift c x) (dist_rad x).ge
    refine h1.trans ?_
    gcongr
    nlinarith [mul_nonneg (mul_nonneg hK.le hM) hd0.le]
  set t := rad x
  set q := t/4
  have hq : d ≤ q := by omega
  have hq0 : (0:ℝ) < q := by exact_mod_cast hd.trans_le hq
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hqt : (t:ℝ)/8 ≤ q := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : t ≤ q*8)
  have hcap := hR q hq
  have hpos : 0 ≤ K*M*d/q := by positivity
  have hfin (a : ℝ) (ha : a ≤ 2/(q:ℝ)^2 * (K*M*d/q)) : a ≤ 1024*K*M*d/(t:ℝ)^3 := by
    refine ha.trans ?_
    have h3 : 2/(q:ℝ)^2 * (K*M*d/q) = 2*K*M*d/(q:ℝ)^3 := by field_simp
    rw [h3,div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := pow_le_pow_left₀ (by positivity) hqt 3
    have h5 : 0 ≤ K*M*d := by positivity
    calc 2*K*M*d * (t:ℝ)^3 = 1024*(K*M*d) * ((t:ℝ)/8)^3 := by ring
      _ ≤ 1024*(K*M*d) * (q:ℝ)^3 := by gcongr
      _ = _ := by ring
  obtain ⟨i,hi⟩ := Radial.exists_rad x
  by_cases hik : i = k
  · subst hik
    have hJ : ∀ {y z : Site} {P Q : Configuration S → ℝ}, Orbit T y P → Orbit T z Q →
        2 * ((q:ℤ)+q) ≤ (Normal.axis i).ht z - (Normal.axis i).ht y →
        |covariance P (LatticeMaximalCorrelation.shift (-(1 • (Normal.axis i).v)) Q) μ -
          2 * covariance P Q μ +
          covariance P (LatticeMaximalCorrelation.shift (1 • (Normal.axis i).v) Q) μ| ≤
          2/(q:ℝ)^2 * (K*M*d/q) := by
      intro y z P Q hP hQ hy
      refine (hcap.curve h (hr.trans hq) hpos hP hQ (.coordinate i) (t := 1) (J := q)
        (by omega) hy).trans ?_
      have h6 : 0 ≤ ((1:ℕ):ℝ)^2/(q:ℝ)^2 * (K*M*d/q) := by positivity
      calc _ ≤ 2 * (((1:ℕ):ℝ)^2/(q:ℝ)^2 * (K*M*d/q)) := by linarith
        _ = _ := by push_cast; ring
    have hv : (1:ℕ) • (Normal.axis i).v = step i := by rw [one_smul]; rfl
    refine hfin _ ?_
    rcases le_total 0 (x i) with hx0 | hx0
    · have h1 := hJ (orbit_zero b) (orbit_shift c x) (by
        simp only [Normal.axis_ht,Pi.zero_apply]
        omega)
      rw [hv,shift_shift,shift_shift,neg_add_eq_sub,add_comm (step i)] at h1
      rw [show lag μ (T b) (T c) (x + step i) - 2 * lag μ (T b) (T c) x +
        lag μ (T b) (T c) (x - step i) = lag μ (T b) (T c) (x - step i) -
          2 * lag μ (T b) (T c) x + lag μ (T b) (T c) (x + step i) by ring]
      exact h1
    · have h1 := hJ (orbit_shift c x) (orbit_zero b) (by
        simp only [Normal.axis_ht,Pi.zero_apply]
        omega)
      rw [hv] at h1
      rw [covariance_comm _ (LatticeMaximalCorrelation.shift (-step i) (T b)),
        covariance_comm _ (T b),
        covariance_comm _ (LatticeMaximalCorrelation.shift (step i) (T b)),
        lag_shift hμ hb hg,lag_shift hμ hb hg,sub_neg_eq_add] at h1
      exact h1
  · refine hfin _ ?_
    have h1 := hcap.slide h (hr.trans hq) hpos (orbit_zero b) (orbit_zero c) hik (t := 1)
      (by omega) (D := t) (by omega) (z := x) (by rw [Int.abs_eq_natAbs,hi])
    have hv : (1:ℕ) • (Normal.axis k).v = step k := by rw [one_smul]; rfl
    rw [hv,lag_second hμ hb hg,abs_neg] at h1
    refine h1.trans_eq ?_
    push_cast
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
