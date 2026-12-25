module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Feature
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Gaussian

/-! Domination of the differences of one spin coordinate. The feature of a label is the
exponential vector of the spin shifted along the coordinate, section 2 of
research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} (β : ℝ) (c : Fin N)

/-- The spin shifted along one coordinate. -/
def shifted (p : ℝ) (x : Spin N) : SpinSpace N := x.val + p • EuclideanSpace.single c (1:ℝ)

theorem inner_shifted (p q : ℝ) (x y : Spin N) :
    ⟪shifted c p x, shifted c q y⟫_ℝ =
      ⟪x.val, y.val⟫_ℝ + q * x.val c + p * y.val c + p * q := by
  simp only [shifted, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp
  ring

theorem norm_shifted_sq (p : ℝ) (x : Spin N) :
    ‖shifted c p x‖ ^ 2 = 1 + 2 * p * x.val c + p ^ 2 := by
  have h : ‖x.val‖ = 1 := by simp
  rw [← real_inner_self_eq_norm_sq, inner_shifted, real_inner_self_eq_norm_sq, h]
  ring

theorem norm_shifted_le (p : ℝ) (x : Spin N) : ‖shifted c p x‖ ≤ 1 + |p| := by
  have h : ‖x.val‖ = 1 := by simp
  refine (norm_add_le _ _).trans ?_
  simp [h, norm_smul]

theorem continuous_shifted (p : ℝ) : Continuous (shifted (N := N) c p) :=
  continuous_subtypeVal.add continuous_const

def coordinateFeature (p : ℝ) (x : Spin N) (g : Fin N → ℝ) : ℝ :=
  Real.exp (β / 2 - β / 2 * ‖shifted c p x‖ ^ 2) * wave (√β • shifted c p x) g

variable {β}

theorem kernel_coordinate (hβ : 0 ≤ β) (p q : ℝ) (x y : Spin N) :
    kernel (noise N) (coordinateFeature β c) p q x y =
      Real.exp (β * (q - p) * (x.val c - y.val c) - β * (p - q) ^ 2 / 2) * link β x y := by
  have h (g : Fin N → ℝ) : coordinateFeature β c p x g * coordinateFeature β c q y g =
      Real.exp (β / 2 - β / 2 * ‖shifted c p x‖ ^ 2) *
        Real.exp (β / 2 - β / 2 * ‖shifted c q y‖ ^ 2) *
          (wave (√β • shifted c p x) g * wave (√β • shifted c q y) g) := by
    unfold coordinateFeature
    ring
  simp only [kernel, h]
  rw [integral_const_mul, integral_wave, inner_smul_left, inner_smul_right, inner_shifted,
    norm_shifted_sq, norm_shifted_sq, link, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  simp only [conj_trivial]
  rw [← mul_assoc, Real.mul_self_sqrt hβ]
  congr 1
  ring

theorem dominated_coordinate (hβ : 0 < β) :
    Dominated β (fun s : Spin N => s.val c) (1 / (2 * β)) := by
  refine dominated_of_feature (γ := noise N) (φ := coordinateFeature β c) (fun p => ?_)
    (fun p => ⟨fun g => Real.exp (β / 2) * tower (√β * (1 + |p|)) g, ?_, ?_, fun x g => ?_⟩)
    (fun p x y => ?_) (fun p x y => ?_) fun b => ⟨0, b / β, fun x y => ?_⟩
  · have h : Continuous (Function.uncurry (coordinateFeature (N := N) β c p)) :=
      (continuous_const.sub (continuous_const.mul
        (((continuous_shifted c p).comp continuous_fst).norm.pow 2))).rexp.mul
        (continuous_wave.comp (f := fun z : Spin N × (Fin N → ℝ) => (√β • shifted c p z.1, z.2))
          ((((continuous_shifted c p).comp continuous_fst).const_smul √β).prodMk continuous_snd))
    exact h.measurable
  · exact ((continuous_tower _).const_mul _ ).measurable
  · exact (memLp_tower _).const_mul _
  · rw [coordinateFeature, abs_of_pos (mul_pos (Real.exp_pos _) (wave_pos _ _))]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (wave_le ?_ g) (wave_pos _ _).le (Real.exp_pos _).le
    · have := mul_nonneg hβ.le (sq_nonneg ‖shifted c p x‖)
      linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg β)]
      exact mul_le_mul_of_nonneg_left (norm_shifted_le c p x) (Real.sqrt_nonneg β)
  · rw [kernel_coordinate c hβ.le]
    exact mul_nonneg (Real.exp_pos _).le (link_pos β x y).le
  · rw [kernel_coordinate c hβ.le]
    simp
  · rw [kernel_coordinate c hβ.le, ← mul_assoc, ← Real.exp_add]
    refine le_of_eq (congrArg (fun r => Real.exp r * link β x y) ?_)
    field_simp
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
