module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Limit

/-!
# The charge of an angle which is constant near the spins

An angle is a combination of small caps around the spins and an angle
vanishing near all of them. The caps read the fluxes through small
spheres, and the rest gives nothing by conservation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension_conformal)
open Stress.Geometry
open Current.SpinOne
open Current.Insertion (slope_continuous slope_compact turn exchange capSlope)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {n : ℕ} {y : Config 2 n} {J : Fin 3 → Point 2 → ℝ} {ξ : Point 2 → ℝ}

/-- A weight vanishing near the singular points makes the product integrable. -/
theorem weight_integrable {φ f : Point 2 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hz : ∀ k, ∀ᶠ p in 𝓝 (y k), φ p = 0) (hf : ∀ p, (∀ k, p ≠ y k) → ContinuousAt f p) :
    Integrable fun p => φ p * f p := by
  have h : Continuous fun p => φ p * f p := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : ∃ k, p = y k
    · obtain ⟨k, rfl⟩ := hp
      refine (continuousAt_const (y := (0 : ℝ))).congr ((hz k).mono fun p hp => ?_)
      dsimp only
      rw [hp, zero_mul]
    · exact hφ.continuousAt.mul (hf p (not_exists.mp hp))
  exact h.integrable_of_hasCompactSupport hc.mul_right

theorem apart_radius (hx : Function.Injective y) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ j k, j ≠ k → s₀ < radius (y j - y k) := by
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k → s < radius (y j - y k) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr fun j => eventually_all.mpr
      fun k => by
        by_cases h : j = k
        · exact Eventually.of_forall fun _ hn => (hn h).elim
        · filter_upwards [eventually_lt_nhds (radius_pos (sub_ne_zero.mpr (hx.ne h)))] with s hs _
          exact hs)
  obtain ⟨s, hs, h₀⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨s, h₀, hs⟩

theorem slope_locally {k : Fin n} (hk : ∃ c : ℝ, ∀ᶠ p in 𝓝 (y k), ξ p = c) (i : Fin 3) :
    ∀ᶠ p in 𝓝 (y k), Insertion.slope ξ i p = 0 := by
  obtain ⟨c, hc⟩ := hk
  filter_upwards [hc.eventually_nhds] with p hp
  have h : ξ =ᶠ[𝓝 p] fun _ => c := hp
  rw [Insertion.slope, h.fderiv_eq, fderiv_fun_const]
  rfl

theorem conserved_continuous (hJ : Conserved J y) (i : Fin 3) (p : Point 2) (hp : ∀ k, p ≠ y k) :
    ContinuousAt (J i) p := (hJ.smooth i p hp).continuousAt

/-- The integral of the current against the gradient of the angle. -/
theorem angle_flux (hJ : Conserved J y) (hy : Function.Injective y) {m : Fin n → ℝ} {r₀ : ℝ}
    (h₀ : 0 < r₀) (hm : ∀ r, 0 < r → r < r₀ → ∀ k, sphereFlux J (y k) r = m k)
    (hξ : ContDiff ℝ ∞ ξ) (hc : HasCompactSupport ξ)
    (hl : ∀ k, ∃ c : ℝ, ∀ᶠ p in 𝓝 (y k), ξ p = c) :
    (∫ p, ∑ i, Insertion.slope ξ i p * J i p) = ∑ k, ξ (y k) * m k := by
  obtain ⟨s, hs, hd⟩ := apart_radius hy
  let r := min (r₀ / 2) (s / 4)
  have hr : 0 < r := lt_min (half_pos h₀) (by positivity)
  have hr₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self h₀)
  have hrs : 4 * r ≤ s := by linarith [min_le_right (r₀ / 2) (s / 4)]
  have hz (k : Fin n) : radius (y k - y k) = 0 := by simp [radius]
  have hav (k : Fin n) : Avoids y (y k) r := by
    refine ⟨hr, fun j => ?_⟩
    by_cases h : j = k
    · rw [h, hz]
      exact hr.ne
    · have := hd j k h
      linarith
  choose w hw hwr hgap hcap using fun k => hJ.capFlux_eq (hav k)
  choose θ hθ using fun k => exists_cap hr (hw k)
  let κ (k : Fin n) : Point 2 → ℝ := capAngle (θ k) (y k)
  have hκ (k : Fin n) : ContDiff ℝ ∞ (κ k) := capAngle_smooth (hθ k).smooth (y k)
  have hκc (k : Fin n) : HasCompactSupport (κ k) := capAngle_compact (hw k).le hr (hθ k) (y k)
  have hκ₁ (k : Fin n) : ∀ᶠ p in 𝓝 (y k), κ k p = 1 := by
    have hc : Tendsto (fun p : Point 2 => radius (p - y k)) (𝓝 (y k)) (𝓝 0) := by
      have h : Tendsto (fun p : Point 2 => radius (p - y k)) (𝓝 (y k)) (𝓝 (radius (y k - y k))) :=
        (continuous_radius.comp (continuous_id.sub (continuous_const (y := y k)))).tendsto (y k)
      rwa [hz] at h
    filter_upwards [hc.eventually_lt_const (sub_pos.mpr (hwr k))] with p hp
    exact (hθ k).inner _ (pow_le_pow_left₀ (Real.sqrt_nonneg _) hp.le 2)
  have hκ₀ (j k : Fin n) (hjk : k ≠ j) : ∀ᶠ p in 𝓝 (y k), κ j p = 0 := by
    have hc : Tendsto (fun p : Point 2 => radius (p - y j)) (𝓝 (y k)) (𝓝 (radius (y k - y j))) :=
      (continuous_radius.comp (continuous_id.sub (continuous_const (y := y j)))).tendsto (y k)
    have hlt : r + w j < radius (y k - y j) := by linarith [hd k j hjk, hwr j]
    filter_upwards [hc.eventually_const_lt hlt] with p hp
    exact (hθ j).outer _ (pow_le_pow_left₀ (add_pos hr (hw j)).le hp.le 2)
  let η : Point 2 → ℝ := fun p => ξ p - ∑ k, ξ (y k) * κ k p
  have hsum : ContDiff ℝ ∞ fun p => ∑ k, ξ (y k) * κ k p :=
    ContDiff.sum fun k _ => contDiff_const.mul (hκ k)
  have hη : ContDiff ℝ ∞ η := hξ.sub hsum
  have hηc : HasCompactSupport η := by
    refine HasCompactSupport.sub hc ?_
    have h : (fun p => ∑ k, ξ (y k) * κ k p) = ∑ k, fun p => ξ (y k) * κ k p := by
      funext p
      rw [Finset.sum_apply]
    rw [h]
    exact HasCompactSupport.finset_sum fun k _ => (hκc k).mul_left
  have hη₀ (k : Fin n) : η =ᶠ[𝓝 (y k)] fun _ => 0 := by
    obtain ⟨c, hck⟩ := hl k
    have h₁ : ∀ᶠ p in 𝓝 (y k), ∀ j, κ j p = if j = k then 1 else 0 :=
      eventually_all.mpr fun j => by
        by_cases h : j = k
        · subst j
          simpa using hκ₁ k
        · simpa [h] using hκ₀ j k (Ne.symm h)
    filter_upwards [hck, h₁] with p hp h₁
    have hv : ξ (y k) = c := hck.self_of_nhds
    simp only [η, h₁, hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hv,
      sub_self]
  have hzero := hJ.angle_zero hη hηc hη₀
  have hslope (i : Fin 3) (p : Point 2) : Insertion.slope η i p =
      Insertion.slope ξ i p - ∑ k, ξ (y k) * capSlope (θ k) i (p - y k) := by
    have h₁ := (hξ.differentiable (by simp) p).hasFDerivAt
    have h₂ : HasFDerivAt (fun p => ∑ k, ξ (y k) * κ k p) (∑ k, ξ (y k) • fderiv ℝ (κ k) p) p :=
      HasFDerivAt.fun_sum fun k _ =>
        (((hκ k).differentiable (by simp) p).hasFDerivAt).const_mul (ξ (y k))
    have h₃ : fderiv ℝ η p = fderiv ℝ ξ p - ∑ k, ξ (y k) • fderiv ℝ (κ k) p := (h₁.sub h₂).fderiv
    rw [Insertion.slope, h₃]
    change Insertion.slope ξ i p - (∑ k, ξ (y k) • fderiv ℝ (κ k) p) (Pi.single i 1) = _
    rw [_root_.sum_apply]
    refine congrArg (Insertion.slope ξ i p - ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [← slope_capAngle (hθ k).smooth]
    rfl
  have hi₁ (i : Fin 3) : Integrable fun p => Insertion.slope ξ i p * J i p :=
    weight_integrable (slope_continuous (hξ.of_le (by simp)) i) (slope_compact hc i)
      (fun k => slope_locally (hl k) i) (conserved_continuous hJ i)
  have hi₂ (k : Fin n) (i : Fin 3) : Integrable fun p => capSlope (θ k) i (p - y k) * J i p := by
    have h := weight_integrable (slope_continuous ((hκ k).of_le (by simp)) i)
      (slope_compact (hκc k) i) (y := y) (fun j => by
        have ho : IsOpen {p : Point 2 | w k < |radius (p - y k) - r|} :=
          isOpen_lt continuous_const ((continuous_radius.comp
            (continuous_id.sub continuous_const)).sub continuous_const).abs
        filter_upwards [ho.mem_nhds (hgap k j)] with p hp
        exact cap_gradient (hw k).le (hwr k) (hθ k) i hp) (conserved_continuous hJ i)
    refine h.congr (.of_forall fun p => ?_)
    dsimp only
    rw [slope_capAngle (hθ k).smooth]
  have hex (p : Point 2) : ∑ i, Insertion.slope η i p * J i p = (∑ i, Insertion.slope ξ i p * J i p) -
      ∑ k, ξ (y k) * ∑ i, capSlope (θ k) i (p - y k) * J i p := by
    simp only [hslope, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp only [hex] at hzero
  rw [integral_sub (integrable_finsetSum _ fun i _ => hi₁ i) (integrable_finsetSum _ fun k _ =>
    (integrable_finsetSum _ fun i _ => hi₂ k i).const_mul _), sub_eq_zero] at hzero
  rw [hzero, integral_finsetSum _ fun k _ =>
    (integrable_finsetSum _ fun i _ => hi₂ k i).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  exact congrArg (ξ (y k) * ·) ((hcap k (θ k) (hθ k)).trans (hm r hr hr₀ k))

/-- The charge of a splitting kernel in the measured unit. -/
theorem mixed_charge (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (spin ∘ l) x = K n l x) (hs : Multiple.HasSingleSplitting G Δ B) (hB : B ≠ 0)
    (h₁ : HasSpinOne (K 4) Δ B) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hξ : ContDiff ℝ ∞ ξ) (hk : HasCompactSupport ξ)
    (hl : ∀ k, ∃ c : ℝ, ∀ᶠ p in 𝓝 (y k), ξ p = c) :
    (∫ p, ∑ i, Insertion.slope ξ i p * G (n + 1) (single_label i l) (Fin.cons p y)) =
      ∑ k, ξ (y k) * (turn (l k) * K n (exchange k l) y) := by
  have hJ := vectorInsertion_of_mixed hν hS h hc hG (evenSpins_of_splitting h hG hs)
  have hq := pairCharge_of_conformal hc
  rw [amplitude_of_splitting (fun l x hx => hG 4 l x hx) hc hs hB h₁] at hq
  have hπ := Real.pi_ne_zero
  rw [show -(4 * Real.pi) * (-1 / (4 * Real.pi)) = 1 by field_simp] at hq
  obtain ⟨s, hs₀, hd⟩ := apart_radius hy
  refine angle_flux (J := fun i p => flowWord G n l i p y) (conserved_word hJ hy l) hy
    (r₀ := s / 2) (half_pos hs₀) (fun r hr hr' k => ?_) hξ hk hl
  have hf := small_flux hν hS h hJ hq l hy k hr fun j hj => by linarith [hd j k hj]
  rwa [one_mul] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
