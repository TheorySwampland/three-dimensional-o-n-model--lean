module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Exchange
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Approximation

/-! The fourth moment of the conditional transverse two-point function in a
field, uniform-phase-diagram/arm/conditional.md, (1). The conditional
expectation is tested against its own cube, and the resulting transverse
reading is nonnegative at zero field for all smaller radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram Plane
open LayerBridge.Capacity (exchange mean_mono mean_const_mul mean_add mean_sub)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

/-- The radius in the plane read from the other coordinates. -/
def rest (a b : Fin N) (x : SpinSpace N) : ℝ :=
  Real.sqrt (1 - ∑ k ∈ (Finset.univ.erase a).erase b, x k ^ 2)

theorem rest_spin (hab : a ≠ b) (s : Spin N) : rest a b s.val = radius a b s := by
  have h1 : ∑ k, s.val k ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq s.val
    rw [norm_eq_of_mem_sphere, one_pow] at this
    exact this.symm
  have h2 := Finset.add_sum_erase Finset.univ (fun k => s.val k ^ 2) (Finset.mem_univ a)
  have h3 := Finset.add_sum_erase (Finset.univ.erase a) (fun k => s.val k ^ 2)
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  rw [rest, show 1 - ∑ k ∈ (Finset.univ.erase a).erase b, s.val k ^ 2 = radius a b s ^ 2 by
    rw [radius_sq hab]
    linarith, Real.sqrt_sq (radius_nonneg s)]

theorem continuous_rest (a b : Fin N) : Continuous (rest a b) :=
  (continuous_const.sub (continuous_finsetSum _ fun k _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.pow 2)).sqrt

/-- The couplings of the angles for prescribed radii. -/
def strength (J : E → ℝ) (h : I → ℝ) (u v : E → I) (ρ : I → ℝ) : E ⊕ I → ℝ :=
  Sum.elim (fun e => J e * (ρ (u e) * ρ (v e))) fun i => h i * ρ i

/-- The conditional pair as a function on vectors of length at most one. -/
def kernel (a b : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (i j : I)
    (x : I → SpinSpace N) : ℝ :=
  rest a b (x i) * rest a b (x j) *
    XY.angleAverage (charge u v) (strength J h u v fun k => rest a b (x k)) 1
      (fun y => XY.im (y i) * XY.im (y j))

theorem kernel_spin (hab : a ≠ b) (σ : I → Spin N) (i j : I) :
    kernel a b u v J h i j (fun k => (σ k).val) = pair a b u v J h σ i j := by
  simp only [kernel, rest_spin hab, pair, bracket]
  rfl

theorem continuous_kernel (i j : I) : Continuous (kernel a b u v J h i j) := by
  have hr (k : I) : Continuous fun x : I → SpinSpace N => rest a b (x k) :=
    (continuous_rest a b).comp (continuous_apply k)
  have hs (k : E ⊕ I) : Continuous fun x : I → SpinSpace N =>
      strength J h u v (fun k => rest a b (x k)) k := by
    cases k with
    | inl e => exact continuous_const.mul ((hr _).mul (hr _))
    | inr i => exact continuous_const.mul (hr i)
  have hw : Continuous fun p : (I → SpinSpace N) × (I → Circle) =>
      XY.angleWeight (charge u v) (strength J h u v fun k => rest a b (p.1 k)) 1 p.2 :=
    (continuous_finsetSum _ fun k _ => ((hs k).comp continuous_fst).mul
      ((XY.realTest (charge u v k) 1).continuous.comp continuous_snd)).rexp
  have hF : Continuous fun p : (I → SpinSpace N) × (I → Circle) =>
      XY.im (p.2 i) * XY.im (p.2 j) *
        XY.angleWeight (charge u v) (strength J h u v fun k => rest a b (p.1 k)) 1 p.2 :=
    (((continuous_im i).mul (continuous_im j)).comp continuous_snd).mul hw
  have hi {G : (I → SpinSpace N) → (I → Circle) → ℝ} (hG : Continuous (Function.uncurry G)) :
      Continuous fun x => ∫ y, G x y ∂XY.product I := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := XY.product I) hG isCompact_univ
  exact ((hr i).mul (hr j)).mul ((hi (G := fun x y => XY.im (y i) * XY.im (y j) *
    XY.angleWeight (charge u v) (strength J h u v fun k => rest a b (x k)) 1 y) hF).div
      (hi (G := fun x y => XY.angleWeight (charge u v)
        (strength J h u v fun k => rest a b (x k)) 1 y) hw)
        fun x => (XY.partition_pos _ _ _).ne')

theorem kernel_congr {x y : I → SpinSpace N} (hxy : ∀ i, ∀ k, k ≠ a → k ≠ b → x i k = y i k)
    (i j : I) : kernel a b u v J h i j x = kernel a b u v J h i j y := by
  have hr (k : I) : rest a b (x k) = rest a b (y k) := by
    refine congrArg Real.sqrt (congrArg _ (Finset.sum_congr rfl fun l hl => ?_))
    have h1 := Finset.mem_erase.mp hl
    rw [hxy k l (Finset.mem_erase.mp h1.2).1 h1.1]
  simp only [kernel, hr]

/-- The transverse reading compared at zero field. -/
def trial (a b c : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (i j : I)
    (x : I → SpinSpace N) : ℝ :=
  3/4 * kernel a b u v J h i j x ^ 4 + 1/8 * (x i c * x i b * (x j c * x j b)) -
    kernel a b u v J h i j x ^ 3 * (x i b * x j b)

theorem continuous_trial (i j : I) : Continuous (trial a b c u v J h i j) := by
  have hk := continuous_kernel (a := a) (b := b) (u := u) (v := v) (J := J) (h := h) i j
  have hc (i : I) (k : Fin N) : Continuous fun x : I → SpinSpace N => x i k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_apply i)
  exact ((continuous_const.mul (hk.pow 4)).add (continuous_const.mul
    (((hc i c).mul (hc i b)).mul ((hc j c).mul (hc j b))))).sub
      ((hk.pow 3).mul ((hc i b).mul (hc j b)))

theorem transverse_trial (hab : a ≠ b) (hca : c ≠ a) (i j : I) :
    Transverse a (trial a b c u v J h i j) := by
  intro x y hxy
  simp only [trial, kernel_congr (fun i k ha _ => hxy i k ha) i j, hxy i b hab.symm,
    hxy j b hab.symm, hxy i c hca, hxy j c hca]

omit [Fintype E] in
theorem mean_combine {H A B D : (I → Spin N) → ℝ} (hH : Continuous H) (hA : Continuous A)
    (hB : Continuous B) (hD : Continuous D) (r s t : ℝ) :
    mean H (fun σ => r * A σ + s * B σ - t * D σ) =
      r * mean H A + s * mean H B - t * mean H D := by
  have h1 : Continuous fun σ => r * A σ := continuous_const.mul hA
  have h2 : Continuous fun σ => s * B σ := continuous_const.mul hB
  have h3 : Continuous fun σ => t * D σ := continuous_const.mul hD
  have h12 : Continuous fun σ => r * A σ + s * B σ := h1.add h2
  rw [mean_sub H h12 h3 hH, mean_add H h1 h2 hH, mean_const_mul, mean_const_mul,
    mean_const_mul]

theorem young (k t : ℝ) : k^3 * t ≤ 3/4 * k^4 + 1/4 * t^4 := by
  nlinarith only [sq_nonneg (k^2 - t^2), sq_nonneg (k - t), sq_nonneg (k + t),
    mul_nonneg (sq_nonneg (k - t)) (sq_nonneg (k + t)), mul_nonneg (sq_nonneg (k - t))
      (add_nonneg (sq_nonneg (k + t)) (mul_nonneg zero_le_two (sq_nonneg k)))]

theorem ambient_zero (r : I → ℝ) (σ : I → Spin N) :
    ambient u v J h a 0 (scale r σ) =
      exchange u v (fun e => J e * (r (u e) * r (v e))) σ := by
  rw [ambient, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [scale, real_inner_smul_left, real_inner_smul_right]
  ring

theorem trial_zero_nonneg (hJ : ∀ e, 0 ≤ J e) (hab : a ≠ b) (hcb : c ≠ b)
    (i j : I) {r : I → ℝ} (hr : r ∈ box I) :
    0 ≤ ∫ σ, weighted u v J h a (trial a b c u v J h i j) 0 (scale r σ) ∂prior I N := by
  let K : E → ℝ := fun e => J e * (r (u e) * r (v e))
  have hK : ∀ e, 0 ≤ K e := fun e => mul_nonneg (hJ e) (mul_nonneg (hr _).1 (hr _).1)
  let H := exchange (N := N) u v K
  have hH : Continuous H := continuous_exchange u v K
  let κ (σ : I → Spin N) : ℝ := kernel a b u v J h i j (scale r σ)
  let ρ := r i * r j
  have hρ : 0 ≤ ρ := mul_nonneg (hr i).1 (hr j).1
  have hρ1 : ρ ≤ 1 := (mul_le_mul (hr i).2 (hr j).2 (hr j).1 zero_le_one).trans_eq (one_mul 1)
  have hκ : Continuous κ := (continuous_kernel i j).comp
    (continuous_scale.comp (continuous_const.prodMk continuous_id))
  have hp : Continuous fun σ : I → Spin N => pair a b u v K 0 σ i j :=
    continuous_pair_reading 0 i j
  have hq : Continuous (quadruple (I := I) c b i j) := continuous_quadruple c b i j
  have hF : Continuous fun σ : I → Spin N => (σ i).val b * (σ j).val b :=
    (continuous_site i b).mul (continuous_site j b)
  have hvis : Visible hab fun σ => κ σ ^ 3 := by
    intro σ x
    refine congrArg (· ^ 3) (kernel_congr (fun l k ha hb => ?_) i j)
    simp only [scale, PiLp.smul_apply, place_other hab σ x l k ha hb]
  have hcond := mean_visible_mul (I := I) (E := E) (u := u) (v := v) (J := K) (h := 0) (U := 0)
    hab (fun _ _ => rfl) continuous_const hvis (hκ.pow 3) hF
  rw [energy_zero] at hcond
  have hbr (σ : I → Spin N) : bracket a b u v K 0 σ
      (fun x => (place hab σ x i).val b * (place hab σ x j).val b) = pair a b u v K 0 σ i j := by
    simp only [place_second, pair]
    rw [← bracket_const_mul]
    congr 1
    funext x
    ring
  simp only [hbr] at hcond
  have h4 := mean_pair_pow_le (N := N) (a := a) (b := b) (c := c) (u := u) (v := v) hK hab hcb i j
  have h40 : 0 ≤ mean H (fun σ => pair a b u v K 0 σ i j ^ 4) := by
    have := mean_mono hH continuous_const (hp.pow 4)
      (fun σ => (by positivity : (0:ℝ) ≤ pair a b u v K 0 σ i j ^ 4))
    rwa [LayerBridge.Capacity.mean_const hH] at this
  have h5 : mean H (fun σ => κ σ ^ 3 * (ρ * pair a b u v K 0 σ i j)) ≤
      3/4 * mean H (fun σ => κ σ ^ 4) + 1/8 * (ρ^2 * mean H (quadruple c b i j)) := by
    have hy (σ : I → Spin N) : κ σ ^ 3 * (ρ * pair a b u v K 0 σ i j) ≤
        3/4 * κ σ ^ 4 + 1/4 * ρ^4 * pair a b u v K 0 σ i j ^ 4 - 0 * 0 :=
      (young (κ σ) (ρ * pair a b u v K 0 σ i j)).trans_eq (by ring)
    have h6 : mean H (fun σ => κ σ ^ 3 * (ρ * pair a b u v K 0 σ i j)) ≤ _ := (mean_mono hH ((hκ.pow 3).mul (continuous_const.mul hp))
      (((continuous_const.mul (hκ.pow 4)).add (continuous_const.mul (hp.pow 4))).sub
        continuous_const) hy).trans_eq (mean_combine hH (A := fun σ => κ σ ^ 4)
          (B := fun σ => pair a b u v K 0 σ i j ^ 4) (D := fun _ => 0) (hκ.pow 4) (hp.pow 4)
            continuous_const (3/4) (1/4 * ρ^4) 0)
    have h7 : ρ^4 ≤ ρ^2 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
    have h8 := mul_le_mul_of_nonneg_right h7 h40
    have h9 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ρ)
    change ρ^2 * (2 * mean H _) ≤ ρ^2 * mean H _ at h9
    nlinarith only [h6, h8, h9]
  have h6 : 0 ≤ mean H (fun σ => trial a b c u v J h i j (scale r σ)) := by
    have he : (fun σ : I → Spin N => trial a b c u v J h i j (scale r σ)) = fun σ =>
        (3/4 * κ σ ^ 4 + 1/8 * ρ^2 * quadruple c b i j σ) -
          ρ * (κ σ ^ 3 * ((σ i).val b * (σ j).val b)) := by
      funext σ
      simp only [trial, quadruple, scale, PiLp.smul_apply, smul_eq_mul, κ, ρ]
      ring
    have hc := mean_combine hH (A := fun σ => κ σ ^ 4) (B := quadruple c b i j)
      (D := fun σ => κ σ ^ 3 * ((σ i).val b * (σ j).val b)) (hκ.pow 4) hq
        ((hκ.pow 3).mul hF) (3/4) (1/8 * ρ^2) ρ
    rw [he, hc, ← hcond, ← mean_const_mul (exchange u v K) _ ρ]
    have he2 : (fun σ : I → Spin N => ρ * (κ σ ^ 3 * pair a b u v K 0 σ i j)) =
        fun σ => κ σ ^ 3 * (ρ * pair a b u v K 0 σ i j) := by
      funext σ
      ring
    rw [he2]
    change 0 ≤ _ - mean H _
    linarith only [h5]
  have h7 : (∫ σ, weighted u v J h a (trial a b c u v J h i j) 0 (scale r σ) ∂prior I N) =
      mean H (fun σ => trial a b c u v J h i j (scale r σ)) * partition H := by
    rw [mean, div_mul_cancel₀ _ (LeeYang.partition_pos hH).ne']
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [weighted, ambient_zero, H, K, mul_comm]
  rw [h7]
  exact mul_nonneg h6 (LeeYang.partition_pos hH).le

/-- The fourth moment of the conditional pair in any nonnegative field. -/
theorem fourth_moment_le (hN : 2 ≤ N.val) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a) (i j : I) :
    2 * mean (Plane.energy a u v J h 0) (fun σ => pair a b u v J h σ i j ^ 4) ≤
      mean (Plane.energy a u v J h 0) (quadruple c b i j) := by
  let H := Plane.energy (N := N) a u v J h 0
  have hH : Continuous H := continuous_energy continuous_const
  have h0 := nonneg_of_continuous (N := N) u v hN hJ hh (continuous_trial (a := a) (b := b)
    (c := c) (J := J) (h := h) i j) (transverse_trial hab hca i j)
      fun r hr => trial_zero_nonneg hJ hab hcb i j hr
  have hs (σ : I → Spin N) : scale 1 σ = fun k => (σ k).val := by
    funext k
    simp [scale]
  have hp : Continuous fun σ : I → Spin N => pair a b u v J h σ i j :=
    continuous_pair_reading h i j
  have hF : Continuous fun σ : I → Spin N => (σ i).val b * (σ j).val b :=
    (continuous_site i b).mul (continuous_site j b)
  have hvis : Visible hab fun σ : I → Spin N => pair a b u v J h σ i j ^ 3 := by
    intro σ x
    simp only [pair, radius_place, bracket_place]
  have hcond := mean_visible_mul (I := I) (E := E) (u := u) (v := v) (J := J) (h := h) (U := 0)
    hab (fun _ _ => rfl) continuous_const hvis (hp.pow 3) hF
  have hbr (σ : I → Spin N) : bracket a b u v J h σ
      (fun x => (place hab σ x i).val b * (place hab σ x j).val b) = pair a b u v J h σ i j := by
    simp only [place_second, pair]
    rw [← bracket_const_mul]
    congr 1
    funext x
    ring
  simp only [hbr] at hcond
  have h1 : (∫ σ, weighted u v J h a (trial a b c u v J h i j) 1 (scale 1 σ) ∂prior I N) =
      mean H (fun σ => (3/4 * pair a b u v J h σ i j ^ 4 + 1/8 * quadruple c b i j σ) -
        pair a b u v J h σ i j ^ 3 * ((σ i).val b * (σ j).val b)) * partition H := by
    rw [mean, div_mul_cancel₀ _ (LeeYang.partition_pos hH).ne']
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [weighted, hs, trial, kernel_spin hab, quadruple]
    rw [mul_comm]
    congr 2
    simp [H, Plane.energy, ambient, exchange, projection]
  rw [h1] at h0
  have h2 := nonneg_of_mul_nonneg_left h0 (LeeYang.partition_pos hH)
  have hc := mean_combine hH (A := fun σ => pair a b u v J h σ i j ^ 4) (B := quadruple c b i j)
    (D := fun σ => pair a b u v J h σ i j ^ 3 * ((σ i).val b * (σ j).val b)) (hp.pow 4)
      (continuous_quadruple c b i j) ((hp.pow 3).mul hF) (3/4) (1/8) 1
  simp only [one_mul] at hc
  rw [hc, ← hcond] at h2
  have h3 : (fun σ : I → Spin N => pair a b u v J h σ i j ^ 3 * pair a b u v J h σ i j) =
      fun σ => pair a b u v J h σ i j ^ 4 := by
    funext σ
    ring
  rw [h3] at h2
  change 2 * mean H _ ≤ mean H _
  linarith only [h2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
