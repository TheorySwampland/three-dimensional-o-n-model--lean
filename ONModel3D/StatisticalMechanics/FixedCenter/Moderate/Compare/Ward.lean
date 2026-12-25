module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Covariance
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bracket

/-! The conditional readings of the plane of `a` and `b` averaged over the outer
coordinates, research/critical-state/work/moderate.md, section 1. The row sum of the
two-point function along the empty axis is the magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open LayerBridge.Capacity (mean_mono mean_const_mul mean_sub mean_add)
open Large.Plane (magnet pair split place bracket radius magnet_nonneg pair_nonneg split_nonneg
  continuous_radius continuous_bracket place_first place_second mean_bracket bracket_const_mul)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ}

omit [Fintype I] in
theorem continuous_radius_at (i : I) : Continuous fun σ : I → Spin N => radius a b (σ i) :=
  (continuous_radius a b).comp (continuous_apply i)

omit [Fintype I] in
theorem continuous_re_at (i : I) :
    Continuous (Function.uncurry fun (_ : I → Spin N) (x : I → Circle) => XY.re (x i)) :=
  Complex.continuous_re.comp (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))

omit [Fintype I] in
theorem continuous_im_at (i : I) :
    Continuous (Function.uncurry fun (_ : I → Spin N) (x : I → Circle) => XY.im (x i)) :=
  Complex.continuous_im.comp (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))

theorem continuous_magnet (u v : E → I) (i : I) :
    Continuous fun σ : I → Spin N => magnet a b u v J g σ i :=
  (continuous_radius_at i).mul (continuous_bracket (continuous_re_at i))

theorem continuous_pair (u v : E → I) (i j : I) :
    Continuous fun σ : I → Spin N => pair a b u v J g σ i j :=
  ((continuous_radius_at i).mul (continuous_radius_at j)).mul
    (continuous_bracket (F := fun _ x => XY.im (x i) * XY.im (x j))
      ((continuous_im_at i).mul (continuous_im_at j)))

theorem continuous_split (u v : E → I) (i j : I) :
    Continuous fun σ : I → Spin N => split a b u v J g σ i j :=
  ((continuous_radius_at i).mul (continuous_radius_at j)).mul
    (continuous_bracket (F := fun _ x => XY.re (x i * x j))
      (Complex.continuous_re.comp (continuous_subtypeVal.comp
        (((continuous_apply i).comp continuous_snd).mul ((continuous_apply j).comp continuous_snd)))))

omit [Fintype E] in
theorem mean_sum {H : (I → Spin N) → ℝ} (hH : Continuous H) {K : Type*} (S : Finset K)
    {F : K → (I → Spin N) → ℝ} (hF : ∀ k ∈ S, Continuous (F k)) :
    mean H (fun σ => ∑ k ∈ S, F k σ) = ∑ k ∈ S, mean H (F k) := by
  simp only [mean, Finset.sum_mul, ← Finset.sum_div]
  rw [integral_finsetSum (f := fun k σ => F k σ * Real.exp (H σ)) _ fun k hk =>
    ((hF k hk).mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)]

section Mean

variable (h : Easy hab J g U) (u v : E → I)
include h

theorem mean_magnet (i : I) : mean (Large.Plane.energy a u v J g U) (fun σ => magnet a b u v J g σ i) =
    mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val a := by
  rw [← mean_bracket hab h.visible h.continuous (continuous_coord i a)]
  refine congrArg (mean _) (funext fun σ => ?_)
  simp only [place_first, bracket_const_mul, magnet]

theorem mean_pair (i j : I) :
    mean (Large.Plane.energy a u v J g U) (fun σ => pair a b u v J g σ i j) =
      mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val b * (σ j).val b := by
  rw [← mean_bracket hab h.visible h.continuous
    (F := fun σ => (σ i).val b * (σ j).val b)
    ((continuous_coord i b).mul (continuous_coord j b))]
  refine congrArg (mean _) (funext fun σ => ?_)
  simp only [place_second, pair]
  rw [← bracket_const_mul]
  exact congrArg _ (funext fun x => by ring)

theorem mean_split (i j : I) :
    mean (Large.Plane.energy a u v J g U) (fun σ => split a b u v J g σ i j) =
      mean (Large.Plane.energy a u v J g U) fun σ =>
        (σ i).val a * (σ j).val a - (σ i).val b * (σ j).val b := by
  rw [← mean_bracket hab h.visible h.continuous
    (F := fun σ => (σ i).val a * (σ j).val a - (σ i).val b * (σ j).val b)
    (((continuous_coord i a).mul (continuous_coord j a)).sub
      ((continuous_coord i b).mul (continuous_coord j b)))]
  refine congrArg (mean _) (funext fun σ => ?_)
  simp only [place_first, place_second, split]
  rw [← bracket_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [XY.real_mul]
  ring

theorem mean_nonneg {F : (I → Spin N) → ℝ} (hF : Continuous F) (h0 : ∀ σ, 0 ≤ F σ) :
    0 ≤ mean (Large.Plane.energy a u v J g U) F := by
  have := mean_mono (h.continuous_energy u v) continuous_const hF h0
  rwa [LayerBridge.Capacity.mean_const (h.continuous_energy u v)] at this

/-- The magnetization is nonnegative. -/
theorem first_nonneg (i : I) : 0 ≤ mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val a := by
  rw [← mean_magnet h]
  exact mean_nonneg h u v (continuous_magnet u v i) fun σ => magnet_nonneg h.bond h.field σ i

/-- The two-point function along the empty axis is nonnegative. -/
theorem empty_nonneg (i j : I) :
    0 ≤ mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val b * (σ j).val b := by
  rw [← mean_pair h]
  exact mean_nonneg h u v (continuous_pair u v i j) fun σ => pair_nonneg h.bond h.field σ i j

theorem split_mean_nonneg (i j : I) : 0 ≤ mean (Large.Plane.energy a u v J g U) fun σ =>
    (σ i).val a * (σ j).val a - (σ i).val b * (σ j).val b := by
  rw [← mean_split h]
  exact mean_nonneg h u v (continuous_split u v i j) fun σ => split_nonneg h.bond h.field σ i j

/-- The fourth power of the magnetization is at most the anisotropy in the plane. -/
theorem first_pow_four_le (i : I) :
    (mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val a) ^ 4 ≤
      mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2 := by
  have hc := h.continuous_energy u v
  have hm := continuous_magnet (a := a) (b := b) (J := J) (g := g) u v i
  have h1 := LayerBridge.Capacity.sq_mean_le hc hm
  have h2 := LayerBridge.Capacity.sq_mean_le hc (F := fun σ => magnet a b u v J g σ i ^ 2)
    (hm.pow 2)
  have h3 := mean_mono hc (F := fun σ => (magnet a b u v J g σ i ^ 2) ^ 2) ((hm.pow 2).pow 2)
    (continuous_split u v i i) fun σ => (pow_mul _ 2 2).symm.trans_le
      (Large.Plane.magnet_pow_four_le_split h.bond h.field σ i)
  rw [mean_split h] at h3
  rw [mean_magnet h] at h1
  simp only [← sq (_ : ℝ)] at h3
  calc _ = ((mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val a) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ _ := h2.trans h3

/-- The Ward identity of the rotations in the plane. -/
theorem ward (i : I) :
    ∑ j, g j * mean (Large.Plane.energy a u v J g U) (fun σ => (σ i).val b * (σ j).val b) =
      mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val a := by
  rw [← mean_magnet h, ← funext fun σ => Large.Plane.sum_pair (a := a) (b := b) (u := u) (v := v)
    (J := J) (h := g) (σ := σ) i]
  rw [mean_sum (h.continuous_energy u v) (F := fun j σ => g j * pair a b u v J g σ i j) _ fun j _ =>
    (continuous_const.mul (continuous_pair u v i j))]
  simp only [mean_const_mul, mean_pair h]

end Mean

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
