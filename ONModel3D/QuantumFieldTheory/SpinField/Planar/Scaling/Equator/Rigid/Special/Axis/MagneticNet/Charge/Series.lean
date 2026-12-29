module

public import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Orthogonal components exhaust a vector if their matrix coefficients
exhaust its coefficients against a total set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open scoped InnerProductSpace ComplexConjugate

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasSum_of_orthogonal_total {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H))
    {x : H} {Y : ι → H} (h : ∀ i, ⟪Y i,x⟫_ℂ = ⟪Y i,Y i⟫_ℂ)
    (ho : ∀ i j, i ≠ j → ⟪Y i,Y j⟫_ℂ = 0)
    (he : ∀ z ∈ P, ∃ i, ⟪z,x⟫_ℂ = ⟪z,Y i⟫_ℂ ∧ ∀ j, j ≠ i → ⟪z,Y j⟫_ℂ = 0) :
    HasSum Y x := by
  let K (i : ι) : Submodule ℂ H := ℂ ∙ Y i
  let Z (i : ι) : K i := ⟨Y i, Submodule.mem_span_singleton_self _⟩
  have hK : OrthogonalFamily ℂ (fun i => K i) (fun i => (K i).subtypeₗᵢ) := by
    intro i j hij v w
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp v.property
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp w.property
    change ⟪(v : H), (w : H)⟫_ℂ = 0
    rw [← ha, ← hb, inner_smul_left, inner_smul_right, ho i j hij, mul_zero, mul_zero]
  have hpart (s : Finset ι) : ∑ i ∈ s, ‖Y i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let w := ∑ i ∈ s, Y i
    have hw : ‖w‖ ^ 2 = ∑ i ∈ s, ‖Y i‖ ^ 2 := hK.norm_sum Z s
    have hr : (⟪w,x⟫_ℂ).re = ∑ i ∈ s, ‖Y i‖ ^ 2 := by
      simp only [w, sum_inner, h]
      change Complex.reLm (∑ i ∈ s, ⟪Y i, Y i⟫_ℂ) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (Y i)).symm
    have hn := sq_nonneg ‖w - x‖
    rw [norm_sub_sq (𝕜 := ℂ)] at hn
    change 0 ≤ ‖w‖ ^ 2 - 2 * (⟪w,x⟫_ℂ).re + ‖x‖ ^ 2 at hn
    rw [hw, hr] at hn
    linarith
  have hs : Summable Y := (hK.summable_iff_norm_sq_summable Z).mpr
    (summable_of_sum_le (fun i => sq_nonneg ‖Y i‖) hpart)
  let y := ∑' i, Y i
  have hy : HasSum Y y := hs.hasSum
  have hcoeff (z : H) (hz : z ∈ P) : ⟪z,y⟫_ℂ = ⟪z,x⟫_ℂ := by
    obtain ⟨i,hi,hj⟩ := he z hz
    have hu : HasSum (fun j => ⟪z,Y j⟫_ℂ) ⟪z,y⟫_ℂ := hy.mapL (innerSL ℂ z)
    exact (hu.unique (hasSum_single i hj)).trans hi.symm
  have hlinear : innerSL ℂ y = innerSL ℂ x := by
    apply ContinuousLinearMap.ext_on hd
    intro z hz
    change ⟪y,z⟫_ℂ = ⟪x,z⟫_ℂ
    rw [← inner_conj_symm y z, ← inner_conj_symm x z, hcoeff z hz]
  have heq : y = x := ext_inner_right ℂ (fun z => DFunLike.congr_fun hlinear z)
  exact heq ▸ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
