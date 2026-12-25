module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Leg

/-! The two windows left over in the expansion of an ordinary label: `remnant` at a point of the
word, of mass `O(ε ^ 2)`, and `far` at the radius `M`, of bounded mass, item 5 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian continuous_laplacian)
open scoped Topology

variable {ε δ M d : ℝ} {x c u : Space} {s : Bool} {L : ℕ}

theorem continuous_shift_norm (c : Space) : Continuous fun x : Space => ‖x - c‖ :=
  (continuous_id.sub continuous_const).norm

theorem tsupport_annulus {f : Space → ℝ} {a b : ℝ} (c : Space)
    (h : ∀ x, ‖x - c‖ < a ∨ b < ‖x - c‖ → f x = 0) :
    tsupport f ⊆ {x | a ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ b} := by
  refine closure_minimal (fun x hx => ?_) ((isClosed_le continuous_const
    (continuous_shift_norm c)).inter (isClosed_le (continuous_shift_norm c) continuous_const))
  by_contra h1
  refine hx (h x ?_)
  by_contra! h2
  exact h1 h2

theorem contDiff_kernel (hδ : 0 < δ) (u : Space) : ContDiff ℝ 2 fun y => source δ (y - u) :=
  contDiff_shift (contDiff_source hδ) u

theorem collar_zero (hδ : 0 < δ) (h : 3 / 2 * δ < ‖x‖) : collar δ x = 0 := by
  have h1 := collar_eq δ 0 x
  simp only [sub_zero] at h1
  rw [h1,laplacian_source hδ h,mul_zero]

theorem continuous_collar (hδ : 0 < δ) (u : Space) : Continuous fun x => collar δ (x - u) := by
  simp only [collar_eq]
  exact continuous_const.mul (continuous_laplacian (contDiff_kernel hδ u))

theorem collar_region (hδ : 0 < δ) (u : Space) :
    tsupport (fun x => collar δ (x - u)) ⊆ closedBall u (3 / 2 * δ) := fun x hx => by
  have h := tsupport_annulus (a := 0) (b := 3 / 2 * δ) u (fun y hy => by
    rcases hy with hy | hy
    · exact absurd hy (not_lt.mpr (norm_nonneg _))
    · exact collar_zero hδ hy) hx
  rw [mem_closedBall,dist_eq_norm]
  exact h.2

/-- The remainder at the point `c`. -/
def remnant (δ ε : ℝ) (u c x : Space) : ℝ := -(4 * Real.pi)⁻¹ *
  laplacian (fun y => cap ε (y - c) * (source δ (y - u) + -source δ (c - u) * 1)) x

/-- The remainder at the radius `M`. -/
def far (δ M : ℝ) (u x : Space) : ℝ := -(4 * Real.pi)⁻¹ *
  laplacian (fun y => cap M (y - 0) * source δ (y - u)) x - collar δ (x - u)

private theorem contDiff_level (hδ : 0 < δ) (u : Space) (t : ℝ) :
    ContDiff ℝ 2 fun y => source δ (y - u) + t * 1 :=
  (contDiff_kernel hδ u).add contDiff_const

private theorem laplacian_level (hδ : 0 < δ) (h : 3 / 2 * δ < ‖x - u‖) (t : ℝ) :
    laplacian (fun y => source δ (y - u) + t * 1) x = 0 := by
  rw [Tensor.laplacian_add_mul (contDiff_kernel hδ u) contDiff_const,laplacian_translate,
    laplacian_source hδ h,laplacian_const]
  ring

theorem continuous_near (hδ : 0 < δ) (ε : ℝ) (u c : Space) : Continuous (remnant δ ε u c) :=
  continuous_const.mul (continuous_laplacian
    ((contDiff_shift (contDiff_cap ε) c).mul (contDiff_level hδ u _)))

theorem continuous_far (hδ : 0 < δ) (M : ℝ) (u : Space) : Continuous (far δ M u) :=
  (continuous_const.mul (continuous_laplacian
    ((contDiff_shift (contDiff_cap M) 0).mul (contDiff_kernel hδ u)))).sub (continuous_collar hδ u)

private theorem cap_near (hε : 0 < ε) (h : ‖x - c‖ < ε) : ∀ᶠ y in 𝓝 x, cap ε (y - c) = 1 := by
  filter_upwards [(isOpen_lt (continuous_shift_norm c) continuous_const).mem_nhds h] with y hy
  exact cap_one hε (le_of_lt hy)

private theorem cap_far (hε : 0 < ε) (h : 3 / 2 * ε < ‖x - c‖) : ∀ᶠ y in 𝓝 x, cap ε (y - c) = 0 := by
  filter_upwards [(isOpen_lt continuous_const (continuous_shift_norm c)).mem_nhds h] with y hy
  exact cap_zero hε (le_of_lt hy)

private theorem laplacian_cap_far {b : Space → ℝ} (hε : 0 < ε) (h : 3 / 2 * ε < ‖x - c‖) :
    laplacian (fun y => cap ε (y - c) * b y) x = 0 := by
  rw [laplacian_congr (g := fun _ => 0) ((cap_far hε h).mono fun y hy => by simp only [hy,zero_mul]),
    laplacian_const]

theorem near_region (hδ : 0 < δ) (hε : 0 < ε) (hd : 3 / 2 * δ < d)
    (h : ∀ x, ‖x - c‖ ≤ 3 / 2 * ε → d ≤ ‖x - u‖) :
    tsupport (remnant δ ε u c) ⊆ {x | ε ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ 3 / 2 * ε} := by
  refine tsupport_annulus c fun x hx => ?_
  rw [remnant]
  rcases hx with hx | hx
  · rw [laplacian_congr (g := fun y => source δ (y - u) + -source δ (c - u) * 1)
      ((cap_near hε hx).mono fun y hy => by simp only [hy,one_mul]),
      laplacian_level hδ (hd.trans_le (h x (by linarith))),mul_zero]
  · rw [laplacian_cap_far hε hx,mul_zero]

theorem far_region (hδ : 0 < δ) (hM : ‖u‖ + 3 / 2 * δ < M) :
    tsupport (far δ M u) ⊆ {x | M ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 3 / 2 * M} := by
  have hM0 : 0 < M := by linarith [norm_nonneg u]
  refine tsupport_annulus 0 fun x hx => ?_
  rw [far,collar_eq]
  rcases hx with hx | hx
  · rw [laplacian_congr (g := fun y => source δ (y - u))
      ((cap_near hM0 hx).mono fun y hy => by simp only [hy,one_mul]),sub_self]
  · rw [laplacian_cap_far hM0 hx,laplacian_translate,laplacian_source hδ ?_]
    · ring
    · rw [sub_zero] at hx
      linarith [norm_le_norm_sub_add x u]

theorem inv_norm_sub {a b : Space} (ha : a ≠ 0) (hb : b ≠ 0) :
    |‖a‖⁻¹ - ‖b‖⁻¹| ≤ ‖a - b‖ * (‖a‖⁻¹ * ‖b‖⁻¹) := by
  have h1 := norm_pos_iff.mpr ha
  have h2 := norm_pos_iff.mpr hb
  have h3 : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) * (‖a‖⁻¹ * ‖b‖⁻¹) := by field_simp
  rw [h3,abs_mul,abs_of_pos (by positivity : 0 < ‖a‖⁻¹ * ‖b‖⁻¹)]
  gcongr
  rw [norm_sub_rev]
  exact abs_norm_sub_norm_le b a

/-- The heights of the two remainders. -/
theorem exists_window_bound : ∃ K : ℝ, 0 < K ∧
    (∀ (δ ε d : ℝ) (u c x : Space), 0 < δ → 0 < ε → 3 / 2 * δ < d →
      (∀ x, ‖x - c‖ ≤ 3 / 2 * ε → d ≤ ‖x - u‖) → |remnant δ ε u c x| ≤ K / (d ^ 2 * ε)) ∧
    ∀ (δ M : ℝ) (u x : Space), 0 < δ → 2 * (‖u‖ + 2 * δ) ≤ M → |far δ M u x| ≤ K / M ^ 3 := by
  obtain ⟨K,hK,h1⟩ := exists_shell_bound
  have hp : |-(4 * Real.pi)⁻¹| ≤ 1 := by
    rw [abs_neg,abs_inv,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  have hs {δ : ℝ} (hδ : 0 < δ) (u x : Space) (t : ℝ) (i : Fin 3) (h : 3 / 2 * δ < ‖x - u‖) :
      |Newton.slope (fun y => source δ (y - u) + t * 1) i x| ≤ (‖x - u‖⁻¹) ^ 2 := by
    have h2 : Newton.slope (fun y => source δ (y - u) + t * 1) i x =
        Newton.slope (source δ) i (x - u) := by
      simp only [Newton.slope]
      rw [fderiv_add_const,fderiv_comp_sub]
    rw [h2]
    exact slope_source hδ h i
  refine ⟨6 * K,by positivity,fun δ ε d u c x hδ hε hd h => ?_,fun δ M u x hδ hM => ?_⟩
  · have hd0 : 0 < d := by linarith
    by_cases hx : 3 / 2 * ε < ‖x - c‖
    · rw [remnant,laplacian_cap_far hε hx,mul_zero,abs_zero]
      positivity
    · have h2 := h x (not_lt.mp hx)
      have h3 := h c (by rw [sub_self,norm_zero]; positivity)
      have h4 := h1 ε c (fun y => source δ (y - u) + -source δ (c - u) * 1) x
        (3 / 2 * ε * (d⁻¹ * d⁻¹)) (d⁻¹ ^ 2) hε (contDiff_level hδ u _)
        (laplacian_level hδ (hd.trans_le h2) _) (by
          rw [source_eq hδ (hd.trans_le h2).le,source_eq hδ (hd.trans_le h3).le,mul_one,← sub_eq_add_neg]
          refine (inv_norm_sub (norm_pos_iff.mp (hd0.trans_le h2))
            (norm_pos_iff.mp (hd0.trans_le h3))).trans ?_
          rw [sub_sub_sub_cancel_right]
          gcongr
          exact not_lt.mp hx) fun i => (hs hδ u x _ i (hd.trans_le h2)).trans (by gcongr)
      rw [remnant,abs_mul]
      refine (mul_le_mul hp h4 (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      have h5 : 3 / 2 * ε * (d⁻¹ * d⁻¹) / ε ^ 2 + d⁻¹ ^ 2 / ε = 5 / 2 * (1 / (d ^ 2 * ε)) := by
        field_simp
        norm_num
      rw [h5,show 6 * K / (d ^ 2 * ε) = 6 * (K * (1 / (d ^ 2 * ε))) by ring]
      have h6 : 0 < K * (1 / (d ^ 2 * ε)) := by positivity
      linarith
  · have hu := norm_nonneg u
    have hM0 : 0 < M := by linarith
    by_cases hx : M ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 3 / 2 * M
    · have h2 : M / 2 ≤ ‖x - u‖ := by
        have := hx.1
        rw [sub_zero] at this
        linarith [norm_le_norm_sub_add x u]
      have h3 : 3 / 2 * δ < ‖x - u‖ := by linarith
      have h4 := h1 M 0 (fun y => source δ (y - u)) x (M / 2)⁻¹ ((M / 2)⁻¹ ^ 2) hM0
        (contDiff_kernel hδ u) (by rw [laplacian_translate,laplacian_source hδ h3]) (by
          rw [source_eq hδ h3.le,abs_of_nonneg (by positivity)]
          exact inv_anti₀ (by positivity) h2) fun i => by
            have h5 := hs hδ u x 0 i h3
            simp only [zero_mul,add_zero] at h5
            exact h5.trans (by gcongr)
      rw [far,collar_zero hδ h3,sub_zero,abs_mul]
      refine (mul_le_mul hp h4 (abs_nonneg _) zero_le_one).trans_eq ?_
      field_simp
      norm_num
    · have h2 : far δ M u x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (far_region hδ (by linarith) h)
      rw [h2,abs_zero]
      positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
