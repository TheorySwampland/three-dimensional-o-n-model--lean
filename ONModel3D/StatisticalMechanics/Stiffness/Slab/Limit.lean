module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Tail
public import ONModel3D.StatisticalMechanics.ExternalField.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Recursion

/-! The stiffness of the state in a homogeneous field, defined by the second moment
of its transverse two-point function. It bounds the second moments of the
periodic kernels along every sequence of prisms with growing periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang Filter
open FixedCenter.Large (prismMap Covering dvd_side)
open ExternalField (selectedState selectedState_spec IsSelected)
open QuantumFieldTheory.SpinField.Critical.Activation
open scoped Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}


/-- The two-point function of the coordinate `j` in the field `h` along the axis `i`. -/
def fieldKernel (β : ℝ) (i j : Fin N) (h : ℝ) (x : Site) : ℝ :=
  ∫ σ, (σ 0).val j * (σ x).val j ∂(selectedState N β (ExternalField.unit i) h).toMeasure

/-- The stiffness in a homogeneous field, for planes which contain the field. -/
def fieldStiffness (β : ℝ) (i j : Fin N) (h : ℝ) : ℝ :=
  h^2 / 2 * ∑' x : Site, (x 0 : ℝ)^2 * fieldKernel β i j h x

/-- The kernel of the field state is nonnegative and has a finite second moment. -/
theorem fieldKernel_moment (h2 : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    (∀ x, 0 ≤ fieldKernel β i j h x) ∧
      Summable fun x : Site => (x 0 : ℝ)^2 * fieldKernel β i j h x := by
  obtain ⟨c, hc, hd⟩ := (selectedState_spec h2 hβ (ExternalField.unit i) hh).transverse
  have hp : ⟪(ExternalField.unit i).val, (ExternalField.unit j).val⟫_ℝ = 0 := by
    change ⟪(EuclideanSpace.single i (1:ℝ) : SpinSpace N), EuclideanSpace.single j (1:ℝ)⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left]
    simp [hij]
  obtain ⟨h0, hs⟩ := hd (ExternalField.unit j) hp
  have hj (s : Spin N) : ⟪(ExternalField.unit j).val, s.val⟫_ℝ = s.val j := by
    change ⟪(EuclideanSpace.single j (1:ℝ) : SpinSpace N), s.val⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left]
    simp
  simp only [hj] at h0 hs
  change ∀ x, 0 ≤ fieldKernel β i j h x at h0
  change Summable fun x : Site => Real.exp (c * ∑ k, |(x k : ℝ)|) * fieldKernel β i j h x at hs
  refine ⟨h0, Summable.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (h0 x)) (fun x => ?_)
    (hs.mul_left (2 / c^2))⟩
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h0 x)
  let s := ∑ k, |(x k : ℝ)|
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : |(x 0 : ℝ)| ≤ s :=
    Finset.single_le_sum (f := fun k => |(x k : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
  have h4 := Real.pow_div_factorial_le_exp (c * s) (mul_nonneg hc.le hs0) 2
  rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num, div_le_iff₀ two_pos, mul_pow] at h4
  have h5 : (x 0 : ℝ)^2 ≤ s^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc 2)]
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg c)
  linarith only [h4, h6]

theorem fieldStiffness_nonneg (h2 : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    0 ≤ fieldStiffness β i j h :=
  mul_nonneg (by positivity) (tsum_nonneg fun x =>
    mul_nonneg (sq_nonneg _) ((fieldKernel_moment h2 hij hβ hh).1 x))

/-- Prisms whose length may grow faster than their section. -/
def prismCovering (κ : ℕ → ℕ) (hκ : ∀ r, r ≤ κ r) : Covering where
  Cell r := ZMod (FixedCenter.Large.side (κ r)) × ZMod (FixedCenter.Large.side r) × ZMod (FixedCenter.Large.side r)
  group _ := inferInstance
  finite _ := inferInstance
  map r := prismMap (FixedCenter.Large.side (κ r)) (FixedCenter.Large.side r)
  surjective r y := ⟨lift y, map_lift y⟩
  fine q hq := by
    filter_upwards [dvd_side hq] with r hr x hx k
    have h1 : 2 * q ∣ FixedCenter.Large.side (κ r) := by
      have h3 : FixedCenter.Large.side r ∣ FixedCenter.Large.side (κ r) := Nat.mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial (hκ r))
      exact hr.trans h3
    have h0 (L : ℕ) (hL : 2 * q ∣ L) (a : ℤ) (ha : (a : ZMod L) = 0) : (q : ℤ) ∣ a :=
      ((Int.natCast_dvd_natCast.mpr (dvd_of_mul_left_dvd hL)).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha))
    have ha : ((x 0 : ℤ) : ZMod (FixedCenter.Large.side (κ r))) = 0 := congrArg Prod.fst hx
    have hb : ((x 1 : ℤ) : ZMod (FixedCenter.Large.side r)) = 0 := congrArg (fun z => z.2.1) hx
    have hc : ((x 2 : ℤ) : ZMod (FixedCenter.Large.side r)) = 0 := congrArg (fun z => z.2.2) hx
    fin_cases k
    · exact h0 _ h1 _ ha
    · exact h0 _ hr _ hb
    · exact h0 _ hr _ hc

/-- The periodic states converge to the state in the field. -/
theorem tendsto_fieldState (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (c : Covering) :
    Tendsto (fun r => fieldState β (c.map r) i h) atTop
      (𝓝 (selectedState N β (ExternalField.unit i) h)) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun μ hμ => ?_
  have h1 := ExternalField.fieldGibbs_of_periodic_cluster c hμ
  exact (selectedState_spec h2 hβ (ExternalField.unit i) hh).unique μ h1.1 h1.2

theorem tendsto_torusKernel (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (c : Covering) (x : Site) :
    Tendsto (fun r => torusKernel (N := N) i j β h (c.map r) (c.map r x)) atTop
      (𝓝 (fieldKernel β i j h x)) := by
  have hs (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val j :=
    (EuclideanSpace.proj j).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  let F : C(SpinConfiguration N, ℝ) := ⟨fun σ => (σ 0).val j * (σ x).val j, (hs 0).mul (hs x)⟩
  refine ((((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _).comp
    (tendsto_fieldState (i := i) h2 hβ hh c))).congr fun r => ?_
  change (∫ σ, F σ ∂(periodLaw (c.map r) (fieldLaw β (c.map r) i h)).toMeasure) = _
  rw [integral_periodLaw _ _ F.continuous, torusKernel, kernel_eq_fieldLaw]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  change (η (c.map r 0)).val j * (η (c.map r x)).val j = _
  rw [map_zero]

/-- The second moments of the periodic kernels are at most that of the field state. -/
theorem eventually_timeMoment_le (h2 : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (κ : ℕ → ℕ) (hκ : ∀ r, r ≤ κ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, h^2 / 2 * timeMoment (N := N) i j β h (FixedCenter.Large.side (κ r)) (FixedCenter.Large.side r) ≤
      fieldStiffness β i j h + ε := by
  obtain ⟨hK, hS⟩ := fieldKernel_moment h2 hij hβ hh
  let r₀ := Real.log (1 + h / (12 * β))
  have hr : 0 < r₀ := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hs : 12 * (β * (Real.exp r₀ - 1)) ≤ h := by
    rw [Real.exp_log (by positivity), add_sub_cancel_left]
    exact le_of_eq (by field_simp)
  let ε' := ε / (h^2 / 2)
  have hε' : 0 < ε' := by positivity
  obtain ⟨R, hR⟩ := exists_nat_gt (12 / (r₀^3 * h) / (ε' / 2))
  have hR0 : (0:ℝ) < R := (by positivity : (0:ℝ) < 12 / (r₀^3 * h) / (ε' / 2)).trans hR
  have hR1 : 1 ≤ R := Nat.cast_pos.mp hR0
  have hRe : 12 / (r₀^3 * h * R) ≤ ε' / 2 := by
    rw [← div_div, div_le_iff₀ hR0]
    exact ((div_lt_iff₀' (by positivity)).mp hR).le
  have hl : Tendsto (fun r => ∑ x ∈ box R, (x 0 : ℝ)^2 * torusKernel (N := N) i j β h
      (prismMap (FixedCenter.Large.side (κ r)) (FixedCenter.Large.side r)) (prismMap (FixedCenter.Large.side (κ r)) (FixedCenter.Large.side r) x)) atTop
        (𝓝 (∑ x ∈ box R, (x 0 : ℝ)^2 * fieldKernel β i j h x)) :=
    tendsto_finsetSum _ fun x _ =>
      (tendsto_torusKernel (i := i) (j := j) h2 hβ hh (prismCovering κ hκ) x).const_mul _
  have hb : ∑ x ∈ box R, (x 0 : ℝ)^2 * fieldKernel β i j h x ≤
      ∑' x : Site, (x 0 : ℝ)^2 * fieldKernel β i j h x :=
    hS.sum_le_tsum _ fun x _ => mul_nonneg (sq_nonneg _) (hK x)
  filter_upwards [hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε')))] with r hr'
  have h3 := timeMoment_le_box (N := N) (L := FixedCenter.Large.side (κ r)) (M := FixedCenter.Large.side r) hij hβ.le hh hr hs hR1
  have h4 : timeMoment (N := N) i j β h (FixedCenter.Large.side (κ r)) (FixedCenter.Large.side r) ≤
      (∑' x : Site, (x 0 : ℝ)^2 * fieldKernel β i j h x) + ε' := by
    linarith only [h3, hr', hb, hRe]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  rw [mul_add, fieldStiffness, mul_div_cancel₀ _ (by positivity : (h^2 / 2 : ℝ) ≠ 0)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
