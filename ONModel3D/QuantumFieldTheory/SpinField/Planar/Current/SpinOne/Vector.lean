module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Linear

/-!
# Vector structure of the limiting pair state

The limiting states of all directions have a common Gram matrix, a
multiple of the dot product. They are therefore linear in the direction.
The same holds for the pair in the normalization of point splitting.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Stress.Insertion
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open Stress.Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Stress.Shear (endpoints endpoints_good endpoints_smooth endpoints_fixed Direction)
open Stress.Shear.Angle (Regular Isotropic Ortho first arc e radius_e pair_e dot_e)
open scoped Topology ContDiff RealInnerProductSpace
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {x y v : Point 2}

private theorem angle_estimate (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hr' : r < 1)
    (hx : radius x = 1) (hy : radius y = 1) :
    |⟪normal G Δ r x, normal G Δ r y⟫ - ‖normal G Δ r x‖ ^ 2 * (x ⬝ᵥ y)| ≤
      loss (shell G Δ r) / r ^ 4 * Real.pi := by
  obtain ⟨z, t, ho, ht, he, hcos⟩ := exists_arc hx hy
  have hg := shell_regular hc hr hr'
  have hi := shell_isotropic hc hr hr'
  have hodd := shell_odd hc hr hr'
  have h := correlation_cosine (f := shell G Δ r ∘ arc x z) (hi.stationary ho) (fun u => by
    simp only [Function.comp_apply, Shear.Angle.arc_period, hodd _ (ho.rotated u).left])
    (hg.smooth ho) t
  have hl : 0 ≤ loss (shell G Δ r) := loss_nonneg hg hi hodd
  have hb : excess (shell G Δ r ∘ arc x z) 0 ≤ loss (shell G Δ r) := by
    rw [excess_zero]
    change ‖first (shell G Δ r) x z‖ ^ 2 - _ ≤ _
    rw [hi.first_sq hg ho (pair_e (by decide : (0 : Fin 3) ≠ 1)), Function.comp_apply,
      Shear.Angle.arc_zero, shell_norm hc hr hr' hx (radius_e 0)]
    unfold loss at hl ⊢
    linarith only [hl]
  rw [Function.comp_apply, Function.comp_apply, Shear.Angle.arc_zero, ← he, hcos] at h
  have hq : ⟪normal G Δ r x, normal G Δ r y⟫ - ‖normal G Δ r x‖ ^ 2 * (x ⬝ᵥ y) =
      (⟪shell G Δ r x, shell G Δ r y⟫ - ‖shell G Δ r x‖ ^ 2 * (x ⬝ᵥ y)) / r ^ 4 := by
    rw [normal, normal, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
  rw [hq, abs_div, abs_of_pos (pow_pos hr 4), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.trans (mul_le_mul hb ht (abs_nonneg _) hl))
    (pow_pos hr 4).le

/-- The Gram matrix of the limiting directions. -/
theorem direction_inner (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hx : radius x = 1) (hy : radius y = 1) :
    ⟪direction G Δ x, direction G Δ y⟫ = vectorNorm G Δ * (x ⬝ᵥ y) := by
  obtain ⟨R, hR, hz⟩ := loss_seq hΔ hc
  have hl := normal_tendsto hΔ hc hx
  have hn : Tendsto (fun r => ‖normal G Δ r x‖ ^ 2) (𝓝[>] 0) (𝓝 (vectorNorm G Δ)) := by
    refine (level_tendsto hΔ hc).congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with t ht ht'
    rw [level, normal, normal, norm_smul, norm_smul, shell_norm hc ht ht' (radius_e 0) hx]
  have hd := ((hl.inner (normal_tendsto hΔ hc hy)).sub (hn.mul_const (x ⬝ᵥ y))).comp hR
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hd (squeeze_zero_norm' ?_ (by simpa using hz.mul_const Real.pi))
  filter_upwards [hR.eventually self_mem_nhdsWithin, hR.eventually
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one))] with n h₀ h₁
  exact angle_estimate hc h₀ h₁ hx hy

theorem direction_norm (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hx : radius x = 1) : ‖direction G Δ x‖ ^ 2 = vectorNorm G Δ := by
  rw [← real_inner_self_eq_norm_sq, direction_inner hΔ hc hx hx, ← radius_sq, hx, one_pow,
    mul_one]

/-- No other spin survives in the limit. -/
theorem direction_linear (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hx : radius x = 1) : direction G Δ x = ∑ i, x i • direction G Δ (e i) := by
  have hs : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
    have h := radius_sq x
    rw [hx, one_pow, dotProduct, Fin.sum_univ_three] at h
    exact h.symm
  have hd (i j : Fin 3) : e i ⬝ᵥ e j = if j = i then 1 else 0 := by
    rw [dot_e]
    simp [Shear.Angle.e, axis, Pi.single_apply]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (direction G Δ x) (∑ i, x i • direction G Δ (e i))]
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    direction_inner hΔ hc hx hx, direction_inner hΔ hc hx (radius_e _),
    direction_inner hΔ hc (radius_e _) (radius_e _), dot_e, hd]
  rw [← radius_sq, hx]
  simp [Fin.sum_univ_three]
  linear_combination (-vectorNorm G Δ) * hs

/-- The pair of point splitting, ordered from its negative end. -/
def spinState (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ) (v : Point 2) : Space G Δ :=
  ((2 * h) ^ (2 * Δ - 2) / (8 * Real.pi * B)) •
    (state G Δ ![0, 1] ![-(h • v), h • v] - state G Δ ![1, 0] ![-(h • v), h • v])

/-- The width-independent factor between the two normalizations. -/
def stateScale (Δ B : ℝ) : ℝ := (2 : ℝ) ^ (2 * Δ - 2) / (8 * Real.pi * B)

theorem spinState_eq (hc : G.IsConformal (fun _ => Δ)) (B : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hv : radius v = 1) : spinState G Δ B r v = (-stateScale Δ B) • normal G Δ r v := by
  have hp : ![-(r • v), r • v] = endpoints r (-v) := by simp [endpoints]
  have hs := shell_odd hc hr hr' v hv
  have hn := (Real.rpow_pos_of_pos hr (2 * Δ)).ne'
  have he : state G Δ ![0, 1] (endpoints r (-v)) - state G Δ ![1, 0] (endpoints r (-v)) =
      (r ^ (2 * Δ))⁻¹ • -shell G Δ r v := by
    rw [← hs, shell, Fin.sum_univ_two]
    simp only [sign, labels, cons_val_zero, cons_val_one, one_mul, neg_mul, neg_smul]
    rw [← sub_eq_add_neg, ← smul_sub, inv_smul_smul₀ hn]
  have hw : (2 * r) ^ (2 * Δ - 2) * (r ^ (2 * Δ))⁻¹ = (2 : ℝ) ^ (2 * Δ - 2) * (r ^ 2)⁻¹ := by
    rw [Real.mul_rpow zero_le_two hr.le, Real.rpow_sub hr, Real.rpow_ofNat]
    field_simp
  rw [spinState, hp, he, normal, smul_smul, smul_smul, smul_neg, ← neg_smul]
  congr 1
  rw [stateScale]
  linear_combination (-(8 * Real.pi * B)⁻¹) * hw

/-- The state of one current at the center in a unit direction. -/
def spinLimit (K : Kernel 2) (Δ B : ℝ) (v : Point 2) : Space (magneticExtension K) Δ :=
  (-stateScale Δ B) • direction (magneticExtension K) Δ v

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

theorem spinState_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) :
    TendstoUniformlyOn (spinState (magneticExtension K) Δ B) (spinLimit K Δ B)
      (𝓝[>] 0) {v | radius v = 1} := by
  have hc := magneticExtension_conformal hν hS h
  have hu := (uniformContinuous_const_smul (-stateScale Δ B)).comp_tendstoUniformlyOn
    (normal_uniform h.lower hc)
  refine hu.congr ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds zero_lt_one)] with t ht ht' v hv
  exact (spinState_eq hc B ht ht' hv).symm

theorem spinState_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (hv : radius v = 1) :
    Tendsto (fun t => spinState (magneticExtension K) Δ B t v) (𝓝[>] 0)
      (𝓝 (spinLimit K Δ B v)) :=
  (spinState_uniform hν hS h B).tendsto_at hv

theorem spinState_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) :
    ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 / 4 → ∀ v, radius v = 1 →
      ‖spinState (magneticExtension K) Δ B t v‖ ≤ C := by
  have hc := magneticExtension_conformal hν hS h
  obtain ⟨C, hb⟩ := shell_bound h.lower hc
  refine ⟨|stateScale Δ B| * Real.sqrt C, fun t ht ht' v hv => ?_⟩
  rw [spinState_eq hc B ht (by linarith) hv, norm_smul, norm_neg, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (abs_nonneg _)
  rw [normal, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, ← pow_mul,
    inv_mul_le_iff₀ (by positivity), mul_comm]
  exact hb t ht ht' v hv

theorem spinLimit_linear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (hv : radius v = 1) :
    spinLimit K Δ B v = ∑ i, v i • spinLimit K Δ B (axis i) := by
  rw [spinLimit, direction_linear h.lower (magneticExtension_conformal hν hS h) hv,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The Gram matrix of the current states is fixed by the spin-one value. -/
theorem spinLimit_inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hx : radius x = 1) (hy : radius y = 1) :
    ⟪spinLimit K Δ B x, spinLimit K Δ B y⟫ =
      spinOneValue (K 4) Δ / (16 * Real.pi ^ 2 * B ^ 2) * (x ⬝ᵥ y) := by
  have he : (fun l => Radial.spin (magneticExtension K) 4 l) = K 4 :=
    funext fun l => magneticExtension_spin K 4 l
  have hp : (2 : ℝ) ^ (2 * Δ - 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [spinLimit, spinLimit, real_inner_smul_left, real_inner_smul_right,
    direction_inner h.lower (magneticExtension_conformal hν hS h) hx hy, vectorNorm, he,
    stateScale, squareScale]
  by_cases hB : B = 0
  · simp [hB]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
