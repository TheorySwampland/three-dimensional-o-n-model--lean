module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Convex.Cone.Extension

/-! A positive family of scalar readings extends to compact windows.
The coefficient vector is kept as a separate coordinate, so relations
among the observed modes require no preliminary choice of a basis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Finsupp (linearCombination single)
open scoped CompactlySupported

variable {X ι : Type} [TopologicalSpace X]

private theorem dominate (f : C_c(X, ℝ)) {w : X → ℝ}
    (hw : Continuous w) (hp : ∀ x, 0 < w x) : ∃ C : ℝ, ∀ x, |f x| ≤ C * w x := by
  have hc : Continuous (fun x => |f x| / w x) := f.continuous.abs.div hw fun x => (hp x).ne'
  obtain ⟨B,hB⟩ := f.hasCompactSupport.bddAbove_image hc.continuousOn
  refine ⟨max 0 B, fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx,abs_zero]
    exact mul_nonneg (le_max_left _ _) (hp x).le
  exact (div_le_iff₀ (hp x)).mp
    ((hB (Set.mem_image_of_mem _ (subset_tsupport f hx))).trans (le_max_right _ _))

private abbrev Joint (ι X : Type) [TopologicalSpace X] :=
  (ι →₀ ℝ) × C_c(X, ℝ)

private def combine (w : ι → X → ℝ) : Joint ι X →ₗ[ℝ] (X → ℝ) where
  toFun u := fun x => linearCombination ℝ w u.1 x + u.2 x
  map_add' a b := by
    funext x
    change linearCombination ℝ w (a.1 + b.1) x + (a.2 + b.2) x =
      (linearCombination ℝ w a.1 x + a.2 x) + (linearCombination ℝ w b.1 x + b.2 x)
    rw [map_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c a := by
    funext x
    change linearCombination ℝ w (c • a.1) x + (c • a.2) x =
      c * (linearCombination ℝ w a.1 x + a.2 x)
    rw [map_smul,mul_add]
    rfl

private def nonnegative (w : ι → X → ℝ) : PointedCone ℝ (Joint ι X) where
  carrier := {u | 0 ≤ combine w u}
  zero_mem' := by change 0 ≤ combine w 0; rw [map_zero]
  add_mem' := by
    intro a b ha hb
    change 0 ≤ combine w (a + b)
    rw [map_add]
    exact add_nonneg ha hb
  smul_mem' := by
    rintro ⟨c,hc⟩ u hu
    change 0 ≤ combine w (c • u)
    rw [map_smul]
    exact fun x => mul_nonneg hc (hu x)

/-- A positive functional on finite combinations gives a single
positive price on all continuous compactly supported functions. -/
theorem positive_extension (w : ι → X → ℝ) (p : ι → ℝ) (i : ι)
    (hw : Continuous (w i)) (hp : ∀ x, 0 < w i x)
    (h : ∀ c, 0 ≤ linearCombination ℝ w c → 0 ≤ linearCombination ℝ p c) :
    ∃ Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ, ∀ (c : ι →₀ ℝ) (f : C_c(X, ℝ)),
      (∀ x, 0 ≤ linearCombination ℝ w c x + f x) →
      0 ≤ linearCombination ℝ p c + Λ f := by
  let U := (LinearMap.snd ℝ (ι →₀ ℝ) C_c(X, ℝ)).ker
  let T := (linearCombination ℝ p).comp (LinearMap.fst ℝ (ι →₀ ℝ) C_c(X, ℝ))
  have hT (u : U) (hu : u.val ∈ nonnegative w) : 0 ≤ T u.val := by
    have hz : u.val.2 = 0 := u.property
    refine h u.val.1 fun x => ?_
    have hh : 0 ≤ linearCombination ℝ w u.val.1 x + u.val.2 x := hu x
    rw [hz] at hh
    simpa using hh
  have hd (u : Joint ι X) : ∃ v : U, v.val + u ∈ nonnegative w := by
    obtain ⟨C,hC⟩ := dominate u.2 hw hp
    refine ⟨⟨(single i C - u.1,0),rfl⟩,?_⟩
    intro x
    change 0 ≤ linearCombination ℝ w (single i C - u.1 + u.1) x + (0 + u.2 : C_c(X,ℝ)) x
    rw [sub_add_cancel, Finsupp.linearCombination_single,zero_add]
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (hC x))
  obtain ⟨G,hG,hg⟩ := riesz_extension (nonnegative w) (T.toPMap U) hT hd
  let A := G.comp (LinearMap.inr ℝ (ι →₀ ℝ) C_c(X, ℝ))
  have he (c : ι →₀ ℝ) (f : C_c(X, ℝ)) (hu : ∀ x, 0 ≤ linearCombination ℝ w c x + f x) :
      0 ≤ linearCombination ℝ p c + A f := by
    have hv : G (c,0) = linearCombination ℝ p c := hG ⟨(c,0),rfl⟩
    change 0 ≤ linearCombination ℝ p c + G (0,f)
    rw [← hv, ← map_add, show ((c,0) + (0,f) : Joint ι X) = (c,f) by simp]
    exact hg _ hu
  refine ⟨PositiveLinearMap.mk₀ A ?_,he⟩
  intro f hf
  simpa using he 0 f (fun x => by simpa using hf x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
