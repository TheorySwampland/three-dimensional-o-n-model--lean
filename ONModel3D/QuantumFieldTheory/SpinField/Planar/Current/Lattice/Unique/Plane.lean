module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cap

/-!
# The normal component vanishes on the plane

The cap of a function of the right side concentrates on the reflection
plane. A symmetric test near one point of the plane reads the sign of the
normal component there. As the cap tends to zero, the component is zero.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {D : VectorKernel}
    {hm : HasProducts μ} {v : Fin 3 → Magnetic K Δ} {T T' : Set (Point 2)} {κ κ' : ℝ}
    {k k' : Fin 3 → Point 2 → ℝ} {ζ : RealTest}
variable {δ N : ℝ} {F : Space μ} {p : Point 2}


/-- A symmetric test which is one near a given point of the plane. -/
theorem exists_spot (hp : p 0 = 0) {w : ℝ} (hw : 0 < w) : ∃ ζ : RealTest, HasCompactSupport ⇑ζ ∧
    (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ (flip 0 x) = ζ x) ∧ (∀ x, ‖x - p‖ ≤ w / 2 → ζ x = 1) ∧
    ∀ x, w ≤ ‖x - p‖ → ζ x = 0 := by
  obtain ⟨ψ, -, hψ₀, -, hin, hout, hψ⟩ := exists_symmetric_bump
  have hw' : 0 < w / 5 := by positivity
  have hzero (x : Point 2) (hx : w ≤ ‖x - p‖) : bump ψ (w / 5) p x = 0 :=
    bump_zero hout hw' (by linarith only [hx, hw])
  have hcomp : HasCompactSupport (bump ψ (w / 5) p) :=
    HasCompactSupport.intro (isCompact_closedBall p w) fun x hx => hzero x (by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      exact hx.le)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (bump ψ (w / 5) p) :=
    (ψ.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hflip : flip 0 p = p := by
    funext i
    by_cases h : i = 0
    · subst i
      simp [flip, hp]
    · simp [flip, h]
  refine ⟨hcomp.toSchwartzMap hsm, hcomp, fun x => hψ₀ _, fun x => ?_, fun x hx => ?_, hzero⟩
  · change ψ ((w / 5)⁻¹ • (flip 0 x - p)) = ψ ((w / 5)⁻¹ • (x - p))
    rw [← hψ ((w / 5)⁻¹ • (x - p))]
    congr 1
    refine Eq.trans ?_ ((flipEquiv 0).map_smul (w / 5)⁻¹ (x - p)).symm
    change _ = (w / 5)⁻¹ • flip 0 (x - p)
    rw [flip_sub, hflip]
  · refine hin _ ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hw'.le, ← div_eq_inv_mul, div_lt_iff₀ hw']
    linarith only [hx, hw]

/-- The cap integrates to the area of the spot. -/
theorem spot_mass {ζ : RealTest} {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (hp : p 0 = 0)
    (htw : 3 * t ≤ w / 2) (hζ : HasCompactSupport ⇑ζ) (hζ₀ : ∀ x, 0 ≤ ζ x)
    (hone : ∀ x, ‖x - p‖ ≤ w / 2 → ζ x = 1) : w ^ 2 ≤ ∫ x, cap t x * ζ x := by
  let I (i : Fin 3) : Set ℝ := Set.Icc (p i - w / 2) (p i + w / 2)
  let g : Fin 3 → ℝ → ℝ := fun i => if i = 0 then fun s => t⁻¹ * deriv rise (t⁻¹ * s)
    else (I i).indicator 1
  have hg₀ : g 0 = fun s => t⁻¹ * deriv rise (t⁻¹ * s) := rfl
  have hg₁ : g 1 = (I 1).indicator 1 := rfl
  have hg₂ : g 2 = (I 2).indicator 1 := rfl
  have harea (i) : ∫ s, (I i).indicator (1 : ℝ → ℝ) s = w := by
    rw [integral_indicator_one measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith only [hw])]
    ring
  have hint (i) : Integrable (g i) := by
    by_cases hi : i = 0
    · subst i
      rw [hg₀]
      exact Integrable.const_mul (((deriv_rise_continuous.integrable_of_hasCompactSupport
        deriv_rise_support).comp_mul_left' (inv_ne_zero ht.ne'))) _
    · simp only [g, hi, ite_false]
      exact (integrable_indicator_iff measurableSet_Icc).mpr
        (continuous_const.integrableOn_Icc)
  have hprod : ∫ x : Point 2, ∏ i : Fin 3, g i (x i) = w ^ 2 := by
    refine (integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 => ℝ) g).trans ?_
    rw [Fin.prod_univ_three, hg₀, hg₁, hg₂, integral_cap ht, harea, harea]
    ring
  rw [← hprod]
  refine integral_mono (Integrable.fintype_prod hint)
    (((cap_continuous t).mul ζ.continuous).integrable_of_hasCompactSupport hζ.mul_left) fun x => ?_
  have hcap : 0 ≤ cap t x := mul_nonneg (inv_nonneg.mpr ht.le) (deriv_rise_nonneg _)
  change ∏ i : Fin 3, g i (x i) ≤ cap t x * ζ x
  rw [Fin.prod_univ_three, hg₀, hg₁, hg₂]
  change cap t x * (I 1).indicator 1 (x 1) * (I 2).indicator 1 (x 2) ≤ _
  by_cases h₁ : x 1 ∈ I 1
  · by_cases h₂ : x 2 ∈ I 2
    · rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂]
      by_cases hc : -3 ≤ t⁻¹ * x 0 ∧ t⁻¹ * x 0 ≤ -2
      · rw [hone x ?_]
        · simp
        · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          have h₃ : -3 * t ≤ x 0 ∧ x 0 ≤ -2 * t := by
            rw [← div_eq_inv_mul, le_div_iff₀ ht, div_le_iff₀ ht] at hc
            exact hc
          fin_cases i
          · change -(w / 2) ≤ x 0 - p 0 ∧ x 0 - p 0 ≤ w / 2
            rw [hp]
            constructor <;> linarith only [h₃.1, h₃.2, htw, ht]
          · change -(w / 2) ≤ x 1 - p 1 ∧ x 1 - p 1 ≤ w / 2
            constructor <;> linarith only [h₁.1, h₁.2]
          · change -(w / 2) ≤ x 2 - p 2 ∧ x 2 - p 2 ≤ w / 2
            constructor <;> linarith only [h₂.1, h₂.2]
      · rw [cap_zero hc]
        simp
    · rw [Set.indicator_of_notMem h₂, mul_zero]
      exact mul_nonneg hcap (hζ₀ x)
  · rw [Set.indicator_of_notMem h₁, mul_zero, zero_mul]
    exact mul_nonneg hcap (hζ₀ x)

/-- The normal component of a function with symmetric approximations is zero on the plane. -/
theorem plane_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hD : Neutral K Δ D v)
    (hδ : 0 < δ) (hF : F ∈ regionSpace (Window.regular hν hS h).products {y | δ < y 0}) (hN : 0 ≤ N)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (happ : ∀ t, 0 < t → t < t₀ → ∃ (m : ℕ) (c : Fin m → Point 2) (r : ℝ)
      (e : Equiv.Perm (Fin m)) (G : Space μ),
      Approximant (Window.regular hν hS h) h.reconstruction F t N r c e G)
    (hp : p 0 = 0) {r : Spacing} (hr : r.val ≤ δ) :
    value K (Window.regular hν hS h).products Δ (v 0) r F p = 0 := by
  let hm := (Window.regular hν hS h).products
  let R : Set (Point 2) := {y | δ < y 0}
  have hR : IsOpen R := half_open δ
  let d : Spacing := ⟨δ / 4, div_pos hδ (by norm_num)⟩
  have hd : d.val = δ / 4 := rfl
  rw [value_radius hν hS h hm hD 0 hR hF (half_clear (by rw [hp]; linarith only [hr]))
    (half_clear (r := d) (by rw [hp, hd]; linarith only [hδ]) : p ∈ clear R d)]
  let u : Point 2 → ℝ := value K hm Δ (v 0) d F
  have hu : ContinuousOn u (clear R d) := value_continuous hν hS h hm hD 0 hR hF
  by_contra hne
  have hq : 0 < u p * u p := mul_self_pos.mpr hne
  have hnear : ∀ᶠ x in 𝓝 p, u p * u p / 2 < u x * u p := by
    have hcl : clear R d ∈ 𝓝 p := by
      have hop : IsOpen {x : Point 2 | x 0 < δ / 4} := isOpen_lt (continuous_apply 0) continuous_const
      refine Filter.mem_of_superset (hop.mem_nhds (by change p 0 < _; rw [hp]; positivity)) fun x hx => ?_
      exact half_clear (by rw [hd]; linarith only [show x 0 < δ / 4 from hx, hδ])
    exact ((hu.continuousAt hcl).mul continuousAt_const).eventually_const_lt (half_lt_self hq)
  obtain ⟨w, hw, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨ζ, hζ, hζ₀, hsym, hone, hzero⟩ := exists_spot hp hw
  obtain ⟨C, hC, hcap⟩ := exists_cap hν hS h ht hD hζ hsym hδ hF hN
  obtain ⟨C₂, -, hf⟩ := front_density hζ
  have hlim : Tendsto (fun t : ℝ => |u p| * (C * t ^ (1 / 25 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (Real.continuousAt_rpow_const 0 (1 / 25) (.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h₁
    have h₂ := ((h₁.const_mul C).const_mul |u p|).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [mul_zero, mul_zero] at h₂
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min (min 1 t₀) (min (δ / 4) (w / 6)) ∧
      |u p| * (C * t ^ (1 / 25 : ℝ)) < u p * u p / 2 * w ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (by positivity : 0 < min (min 1 t₀) (min (δ / 4) (w / 6)))),
      hlim.eventually_lt_const (by positivity : 0 < u p * u p / 2 * w ^ 2)] with t h₁ h₂ h₃
      using ⟨h₁, h₂, h₃⟩
  obtain ⟨t, h₀, hmin, hlt⟩ := hsmall.exists
  simp only [lt_min_iff] at hmin
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hmin
  obtain ⟨m, c, s, e, G, hG⟩ := happ t h₀ h₂
  let τ : Spacing := ⟨t, h₀⟩
  have hbound := hcap τ h₁.le (by linarith only [h₃]) m c s e G hG
  have hstrip {s : Spacing} (hs : s.val ≤ δ) : strip ζ t ⊆ clear R s := fun x hx =>
    half_clear (by linarith only [strip_left h₀ hx, hs, h₀])
  rw [smeared_radius hν hS h hD hR hF (hf t) (hstrip (by linarith only [h₃, h₀] : τ.val ≤ δ))
    (hstrip (by rw [hd]; linarith only [hδ]) : strip ζ t ⊆ clear R d)] at hbound
  have hs : smeared K hm Δ v d (front ζ t) F = ∫ x, cap t x * ζ x * u x := by
    rw [smeared, Fin.sum_univ_three]
    simp [front, u]
  rw [hs] at hbound
  have hint : Integrable fun x => cap t x * ζ x * u x :=
    (hf t).integrable 0 (hu.mono (hstrip (by rw [hd]; linarith only [hδ])))
  have hlow : u p * u p / 2 * w ^ 2 ≤ (∫ x, cap t x * ζ x * u x) * u p := by
    refine (mul_le_mul_of_nonneg_left (spot_mass hw h₀ hp (by linarith only [h₄]) hζ hζ₀ hone)
      (by positivity)).trans ?_
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_mono ((((cap_continuous t).mul ζ.continuous).integrable_of_hasCompactSupport
      hζ.mul_left).const_mul _) (hint.mul_const _) fun x => ?_
    have hc : 0 ≤ cap t x := mul_nonneg (inv_nonneg.mpr h₀.le) (deriv_rise_nonneg _)
    dsimp only
    by_cases hx : dist x p < w
    · have h₅ := mul_le_mul_of_nonneg_left (hball hx).le (mul_nonneg hc (hζ₀ x))
      linarith only [h₅]
    · rw [hzero x (by rw [← dist_eq_norm]; exact not_lt.mp hx)]
      simp
  have hup : (∫ x, cap t x * ζ x * u x) * u p ≤ |u p| * (C * t ^ (1 / 25 : ℝ)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  linarith only [hlt, hlow, hup]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
