module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the adjoint derivative by testing on each layer.
The raising norm differs from the lowering norm by twice the energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

attribute [local instance] InnerProductSpace.complexToReal

variable {K : H →L[ℂ] H}

theorem real_orthogonal (hs : Levels K) (hx : x ∈ layer K d) (hy : y ∈ layer K e)
    (hne : d ≠ e) : ⟪x,y⟫_ℝ = 0 := by
  rw [real_inner_eq_re_inner ℂ, ← inner_part hx, part_other hs.symmetric hy hne,
    inner_zero_right, map_zero]

attribute [local instance] layer_complete

theorem eq_of_layer_test (hs : Levels K)
    (h : ∀ e, ∀ z ∈ layer K e, ⟪z,x⟫_ℝ = ⟪z,y⟫_ℝ) : x = y := by
  refine hs.eq_of_part fun e => ext_inner_left ℝ fun z => ?_
  have he := h e _ (part_mem K e z)
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ] at he ⊢
  rw [part, ← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right]
  exact he

theorem slope_pair (hs : Levels (unitRadial J l p)) (hx : x ∈ layer T d)
    (hy : y ∈ layer T e) :
    ⟪lower J l p e y - e • y,x⟫_ℝ = ⟪y,raise J l p d x - d • x⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  congr 1
  · by_cases he : e = d+1
    · subst e
      rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, lower_pair, add_sub_cancel_right]
    rw [real_orthogonal hs (lower_mem e y) hx (fun h => he (sub_eq_iff_eq_add.mp h)),
      real_orthogonal hs hy (raise_mem d x) he]
  by_cases he : e = d
  · rw [he]
  rw [real_orthogonal hs hy hx he, mul_zero, mul_zero]

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

private theorem reverse_limit (hx : x ∈ layer T d)
    (hy : Tendsto (quotient (reverse J l p) x) (𝓝[>] 0) (𝓝 y)) :
    y = raise J l p d x - d • x := by
  refine eq_of_layer_test hs fun e z hz => ?_
  rw [← slope_pair hs hx hz]
  have h₁ := (tendsto_const_nhds (x := z)).inner (𝕜 := ℝ) hy
  have h₂ := (bend_slope hh hs hz).inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [quotient, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, reverse_inner hh (le_of_lt ht)]

theorem reverse_slope (hx : x ∈ layer T d) :
    Tendsto (fun t : ℝ => t⁻¹ • (reverse J l p t x - x)) (𝓝[>] 0)
      (𝓝 (raise J l p d x - d • x)) := by
  obtain ⟨y,hy,_⟩ := reverse_slope_exists hh hs hx
  rw [← reverse_limit hh hs hx hy]
  exact hy

theorem norm_raise (hx : x ∈ layer T d) :
    ‖raise J l p d x‖^2 = 2*d*‖x‖^2 + ‖lower J l p d x‖^2 := by
  obtain ⟨y,hy,he⟩ := reverse_slope_exists hh hs hx
  rw [reverse_limit hh hs hx hy, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, real_inner_smul_right, real_orthogonal hs (raise_mem d x) hx
      (by linarith), real_orthogonal hs (lower_mem d x) hx (by linarith)] at he
  linarith

theorem diagonal (hx : x ∈ layer T d) :
    lower J l p (d+1) (raise J l p d x) =
      raise J l p (d-1) (lower J l p d x) + (2*d : ℝ) • x := by
  have hid (z : H) (hz : z ∈ layer T d) :
      ⟪z,lower J l p (d+1) (raise J l p d x) -
        (raise J l p (d-1) (lower J l p d x) + (2*d : ℝ) • x)⟫_ℝ = 0 := by
    have hp : ⟪z,lower J l p (d+1) (raise J l p d x)⟫_ℝ =
        ⟪raise J l p d z,raise J l p d x⟫_ℝ := by
      rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, raise_pair]
    have hq : ⟪z,raise J l p (d-1) (lower J l p d x)⟫_ℝ =
        ⟪lower J l p d z,lower J l p d x⟫_ℝ := by
      rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, lower_pair]
    have hm := norm_raise hh hs ((layer T d).sub_mem hz hx)
    rw [map_sub, map_sub, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
      norm_raise hh hs hx, norm_raise hh hs hz] at hm
    rw [inner_sub_right, inner_add_right, hp, hq, real_inner_smul_right]
    linarith
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  refine hid _ ((layer T d).sub_mem ?_ ((layer T d).add_mem ?_ ?_))
  · simpa only [add_sub_cancel_right] using lower_mem (J := J) (l := l) (p := p)
      (d+1) (raise J l p d x)
  · simpa only [sub_add_cancel] using raise_mem (J := J) (l := l) (p := p)
      (d-1) (lower J l p d x)
  rw [← Complex.coe_smul]
  exact Submodule.smul_mem _ _ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
