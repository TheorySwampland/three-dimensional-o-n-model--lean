module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Riemann
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Spread
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianScale

/-! The two-point function at single sites from the Newton pairing of the
field limit. Two windows around the endpoints have a small fixed radius,
the scale tends to infinity first, large-charge/exponent.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian (Mesh.Input)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (scaledWindow scaledWindow_apply
  scaledWindow_compact)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N} {m : ℕ → ℕ}
  {c : ℝ}

/-- The window of radius `3 r` around `ξ`. -/
def spot (ξ : Point 2) {r : ℝ} (hr : 0 < r) : RealTest := scaledWindow plateau ξ hr

theorem spot_nonneg (ξ : Point 2) {r : ℝ} (hr : 0 < r) (x : Point 2) : 0 ≤ spot ξ hr x := by
  rw [spot, scaledWindow_apply]
  exact plateau_nonneg _

theorem spot_compact (ξ : Point 2) {r : ℝ} (hr : 0 < r) : HasCompactSupport (⇑(spot ξ hr)) :=
  scaledWindow_compact plateauBump.hasCompactSupport ξ hr

theorem norm_of_spot {ξ : Point 2} {r : ℝ} {hr : 0 < r} {x : Point 2} (hx : spot ξ hr x ≠ 0) :
    ‖x - ξ‖ ≤ 3 * r := by
  by_contra h
  refine hx ?_
  rw [spot, scaledWindow_apply]
  refine plateauBump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr]
  change r * 3 ≤ _
  linarith [not_le.mp h]

theorem integral_spot_pos (ξ : Point 2) {r : ℝ} (hr : 0 < r) : 0 < ∫ x, spot ξ hr x := by
  refine (spot ξ hr).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (spot_compact ξ hr) (spot_nonneg ξ hr) (x := ξ) ?_
  rw [spot, scaledWindow_apply, sub_self, smul_zero, plateau_one (by simp)]
  exact one_ne_zero

/-- The Newton kernel at a displacement. -/
def newtonValue (ξ : Point 2) : ℝ := (4 * Real.pi * Real.sqrt (∑ i, ξ i ^ 2))⁻¹

theorem sum_sq_pos {ξ : Point 2} (hξ : ξ ≠ 0) : 0 < ∑ i, ξ i ^ 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,by
    have : ξ i ≠ 0 := hi
    positivity⟩

theorem continuousAt_newtonValue {ξ : Point 2} (hξ : ξ ≠ 0) : ContinuousAt newtonValue ξ := by
  have h := (Real.sqrt_pos.mpr (sum_sq_pos hξ)).ne'
  have := Real.pi_ne_zero
  unfold newtonValue
  refine ContinuousAt.inv₀ (Continuous.continuousAt (by fun_prop)) (by positivity)

theorem norm_latticePoint {a : ℝ} (ha : 0 ≤ a) (x : Site) : ‖latticePoint a x‖ = a * dist x 0 := by
  have h : latticePoint a x = a • fun i => (x i : ℝ) := rfl
  rw [h, norm_smul, Real.norm_of_nonneg ha, dist_zero_right]
  congr 1

theorem latticePoint_sub (a : ℝ) (x y : Site) :
    latticePoint a (x - y) = latticePoint a x - latticePoint a y := by
  funext i
  simp [latticePoint, mul_sub]

/-- The pairing of two windows in units of the density. -/
theorem density_unit (hi : Mesh.Input ν) (j : ℕ) (s t : ℝ) :
    amplitude ν (meshRadius (mesh j))^2 * (s * t) =
      (density ν (2^j))⁻¹ * (s / ((2^j : ℕ) : ℝ)^3 * (t / ((2^j : ℕ) : ℝ)^3)) := by
  have hX := (susceptibility_pos hi.positive.twoPoint_nonneg (2^j)).ne'
  have h2 : (((2^j : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [meshRadius_mesh, eq_inv_of_mul_eq_one_left
    (amplitude_sq_mul hi.positive.twoPoint_nonneg (n := 2^j) (by positivity)), density]
  field_simp

/-- Sites whose rescaled positions converge away from the origin. -/
theorem point_limit (hi : Mesh.Input ν) (hm : Tendsto m atTop atTop)
    (hl : HasFieldLimit atTop (fun k => ν.map
      (latticeField (varianceUnit ν hi.positive.twoPoint_nonneg) (mesh (m k)))) μ)
    (hn : ∀ (b : SpinSpace N) (u v : RealTest), HasCompactSupport (⇑u) → HasCompactSupport (⇑v) →
      (∫ ω, ω (OrderedPhase.directionTest b u) * ω (OrderedPhase.directionTest b v) ∂μ.toMeasure) =
        ‖b‖^2 * (c * newtonPair u v))
    {x : ℕ → Site} {ξ : Point 2} (hξ : ξ ≠ 0)
    (hx : Tendsto (fun k => latticePoint (mesh (m k)).val (x k)) atTop (𝓝 ξ)) :
    Tendsto (fun k => spinTwoPoint ν (x k) / density ν (2^(m k))) atTop
      (𝓝 (N * (c * newtonValue ξ))) := by
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let a := min (‖ξ‖/2) 1
  have ha : 0 < a := by positivity
  obtain ⟨C,hC,hs⟩ := spread hi ha (min_le_right _ _)
  rw [Metric.tendsto_atTop']
  intro ε hε
  let η := ε / (4 * (C + N * |c| + 1))
  have hη : 0 < η := by positivity
  obtain ⟨r₀,hr₀,hr₁⟩ := Metric.continuousAt_iff.mp (continuousAt_newtonValue hξ) η hη
  let r := min (r₀/8) (min (a/200) (η/8))
  have hr : 0 < r := by positivity
  have hr2 : r ≤ r₀/8 := min_le_left _ _
  have hr3 : r ≤ a/200 := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ η/8 := (min_le_right _ _).trans (min_le_right _ _)
  let u := spot 0 hr
  let v := spot ξ hr
  have hu : 0 < ∫ x, u x := integral_spot_pos 0 hr
  have hv : 0 < ∫ x, v x := integral_spot_pos ξ hr
  have hF := isLatticeField (N := N) (varianceUnit ν hi.positive.twoPoint_nonneg)
  let i : Fin N := ⟨0,N.pos⟩
  let S (w : RealTest) (k : ℕ) : ℝ :=
    (∑' x : Site, w (latticePoint (mesh (m k)).val x)) / ((2^(m k) : ℕ) : ℝ)^3
  have h2 : Tendsto (fun k => 2^(m k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp hm
  have hS (w : RealTest) (hw : HasCompactSupport (⇑w)) : Tendsto (S w) atTop (𝓝 (∫ x, w x)) := by
    refine ((riemann w.continuous hw).comp h2).congr fun k => ?_
    simp only [S, Function.comp_apply, mesh_val, Nat.cast_pow, Nat.cast_ofNat]
  let P (k : ℕ) : ℝ := ∫ σ, latticeField (varianceUnit ν hi.positive.twoPoint_nonneg)
    (mesh (m k)) σ (componentTest i u) * latticeField (varianceUnit ν hi.positive.twoPoint_nonneg)
    (mesh (m k)) σ (componentTest i v) ∂ν.toMeasure
  have hP : Tendsto P atTop (𝓝 (c * newtonPair u v)) := by
    have h := (hl.2 2 ![componentTest i u,componentTest i v]).2.2
    have he := hn (EuclideanSpace.single i 1) u v (spot_compact _ hr) (spot_compact _ hr)
    rw [show ‖(EuclideanSpace.single i 1 : SpinSpace N)‖ = 1 by simp, one_pow, one_mul] at he
    rw [← he]
    refine (h.congr fun k => ?_).trans_eq ?_
    · simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact integral_map (hF _).1.aemeasurable
        ((continuous_eval_const _).mul (continuous_eval_const _)).aestronglyMeasurable
    · simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
  have hnp : |newtonPair u v - newtonValue ξ * ((∫ x, u x) * ∫ y, v y)| ≤
      η * ((∫ x, u x) * ∫ y, v y) := by
    refine newton_close (spot_nonneg _ hr) (spot_nonneg _ hr) fun p q hp hq => ?_
    have h1 := norm_of_spot hp
    have h2 := norm_of_spot hq
    have h3 : dist (q - p) ξ < r₀ := by
      rw [dist_eq_norm, show q - p - ξ = (q - ξ) - (p - 0) by abel]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have h4 := hr₁ h3
    rw [Real.dist_eq] at h4
    refine le_of_eq_of_le ?_ h4.le
    unfold newtonValue
    simp only [Pi.sub_apply, sub_sq_comm (q _)]
  have hq : Tendsto (fun k => N * P k / (S u k * S v k)) atTop
      (𝓝 (N * (c * newtonPair u v) / ((∫ x, u x) * ∫ y, v y))) :=
    (hP.const_mul _).div ((hS u (spot_compact _ hr)).mul (hS v (spot_compact _ hr)))
      (mul_pos hu hv).ne'
  have hclose : |N * (c * newtonPair u v) / ((∫ x, u x) * ∫ y, v y) - N * (c * newtonValue ξ)| ≤
      N * |c| * η := by
    have hI := mul_pos hu hv
    rw [show N * (c * newtonPair u v) / ((∫ x, u x) * ∫ y, v y) - N * (c * newtonValue ξ) =
      N * c * ((newtonPair u v - newtonValue ξ * ((∫ x, u x) * ∫ y, v y)) /
        ((∫ x, u x) * ∫ y, v y)) by
        rw [sub_div, mul_div_cancel_right₀ _ hI.ne']
        ring, abs_mul, abs_mul, abs_of_pos hN, abs_div,
      abs_of_pos hI]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hI).mpr hnp) (by positivity)
  have hd : ∀ᶠ k in atTop, |N * P k / (S u k * S v k) - spinTwoPoint ν (x k) /
      density ν (2^(m k))| ≤ C * η := by
    have hR : Tendsto (fun k => a * ((2^(m k) : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp h2).const_mul_atTop ha
    filter_upwards [(hS u (spot_compact _ hr)).eventually (lt_mem_nhds hu),
      (hS v (spot_compact _ hr)).eventually (lt_mem_nhds hv), hR.eventually_ge_atTop 16,
      Metric.tendsto_atTop'.mp hx r hr |>.choose_spec |> fun h => eventually_gt_atTop _ |>.mono h]
      with k hSu hSv h16 hxk
    let R : ℝ := ((2^(m k) : ℕ) : ℝ)
    have hR0 : 0 < R := by positivity
    have hmR : (mesh (m k)).val = R⁻¹ := by simp only [mesh_val, R, Nat.cast_pow, Nat.cast_ofNat]
    have hnorm (z : Site) : ‖latticePoint (mesh (m k)).val z‖ = dist z 0 / R := by
      rw [norm_latticePoint (mesh (m k)).property.le, hmR, inv_mul_eq_div]
    have hD := density_pos hi (R := 2^(m k)) (by positivity)
    have hxa : a * R ≤ dist (x k) 0 := by
      rw [← le_div_iff₀ hR0, ← hnorm]
      have h1 := norm_sub_norm_le ξ (latticePoint (mesh (m k)).val (x k))
      rw [← dist_eq_norm, dist_comm] at h1
      have h2 : a ≤ ‖ξ‖/2 := min_le_left _ _
      linarith
    have h := pair_close hi.symmetric hi.reflected.stationary hF (mesh (m k)) i
      (spot_nonneg 0 hr) (spot_nonneg ξ hr) (spot_compact 0 hr) (spot_compact ξ hr)
      (g := spinTwoPoint ν (x k)) (δ := C * (8*r) * density ν (2^(m k))) fun p q hp hq => by
        have h1 := norm_of_spot hp
        have h2 := norm_of_spot hq
        have h3 : dist (q - p - x k) 0 / R ≤ 8*r := by
          rw [← hnorm, latticePoint_sub, latticePoint_sub,
            show latticePoint (mesh (m k)).val q - latticePoint (mesh (m k)).val p -
              latticePoint (mesh (m k)).val (x k) = (latticePoint (mesh (m k)).val q - ξ) -
                (latticePoint (mesh (m k)).val p - 0) -
                (latticePoint (mesh (m k)).val (x k) - ξ) by abel]
          refine (norm_sub_le _ _).trans ?_
          have h4 := norm_sub_le (latticePoint (mesh (m k)).val q - ξ)
            (latticePoint (mesh (m k)).val p - 0)
          rw [dist_eq_norm] at hxk
          linarith
        have h4 := hs (2^(m k)) h16 (x k) (q - p - x k) hxa (by
          rw [div_le_iff₀ hR0] at h3
          nlinarith)
        rw [add_sub_cancel] at h4
        refine h4.trans ?_
        gcongr
    rw [density_unit hi] at h
    change |N * P k - _ * (_ * (S u k * S v k))| ≤ _ * (_ * (S u k * S v k)) at h
    have hSS := mul_pos hSu hSv
    have h5 : |N * P k / (S u k * S v k) - spinTwoPoint ν (x k) / density ν (2^(m k))| ≤
        C * (8*r) := by
      rw [show N * P k / (S u k * S v k) - spinTwoPoint ν (x k) / density ν (2^(m k)) =
        (N * P k - spinTwoPoint ν (x k) * ((density ν (2^(m k)))⁻¹ * (S u k * S v k))) /
          (S u k * S v k) by field_simp, abs_div, abs_of_pos hSS, div_le_iff₀ hSS]
      refine h.trans_eq ?_
      field_simp
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    linarith
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp
    (hd.and (Metric.tendsto_nhds.mp hq η hη))
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨h1,h2⟩ := hk₀ k (le_of_lt hk)
  rw [Real.dist_eq] at h2 ⊢
  have h3 := abs_sub_le (spinTwoPoint ν (x k) / density ν (2^(m k))) (N * P k / (S u k * S v k))
    (N * (c * newtonValue ξ))
  have h4 := abs_sub_le (N * P k / (S u k * S v k))
    (N * (c * newtonPair u v) / ((∫ x, u x) * ∫ y, v y)) (N * (c * newtonValue ξ))
  rw [abs_sub_comm] at h1
  have h5 : (C + N * |c| + 1) * η = ε/4 := by
    simp only [η]
    field_simp
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
