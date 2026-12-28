module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The smeared inverted partner

The power is the magnetic factor combined with the three-dimensional
Jacobian. Away from the null cone this gives a genuine real Schwartz
test whose support is contained in the inverted compact set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion

open Critical QFTInfra.Foundation UniqueCFT.Diamond Set
open scoped ContDiff Topology

variable {f : RealTest} {x : Point 2}

theorem point_smooth (past : Bool) (hx : minkowski x x ≠ 0) :
    ContDiffAt ℝ ∞ (point past) x := by
  have h : ContDiff ℝ ∞ (fun y => -minkowski y y) := by unfold minkowski; fun_prop
  exact (h.contDiffAt.inv (neg_ne_zero.mpr hx)).smul (turn past).contDiff.contDiffAt

def value (past : Bool) (Δ : ℝ) (f : RealTest) (y : Point 2) :=
  |minkowski y y| ^ (Δ - 3) * f (point past y)

variable (past : Bool) (Δ : ℝ) (hf : Inside region f)
    (h : ∀ x ∈ tsupport ⇑f, minkowski x x ≠ 0)

include hf h

theorem image_compact : IsCompact (point past '' tsupport ⇑f) :=
  hf.1.isCompact.image_of_continuousOn
    fun y hy => (point_smooth past (h y hy)).continuousAt.continuousWithinAt

theorem value_support : tsupport (value past Δ f) ⊆ point past '' tsupport ⇑f := by
  refine closure_minimal ?_ (image_compact past hf h).isClosed
  intro y hy
  have hm : point past y ∈ tsupport ⇑f := by
    apply subset_tsupport
    intro hh
    exact hy (show value past Δ f y = 0 by rw [value, hh, mul_zero])
  have h₀ := h _ hm
  rw [point_interval] at h₀
  exact ⟨_, hm, twice past (by simpa using inv_ne_zero h₀)⟩

theorem compact : HasCompactSupport (value past Δ f) :=
  (image_compact past hf h).of_isClosed_subset (isClosed_tsupport _) (value_support past Δ hf h)

theorem smooth : ContDiff ℝ ∞ (value past Δ f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport (value past Δ f)
  · obtain ⟨y, hy, rfl⟩ := value_support past Δ hf h hx
    have he : minkowski (point past y) (point past y) ≠ 0 := by
      rw [point_interval]
      exact inv_ne_zero (h y hy)
    have hc : ContDiff ℝ ∞ (fun z => minkowski z z) := by unfold minkowski; fun_prop
    exact ((hc.contDiffAt.abs he).rpow_const_of_ne (abs_pos.mpr he).ne').mul
      (f.smooth'.contDiffAt.comp _ (point_smooth past he))
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

def window : RealTest :=
  (compact past Δ hf h).toSchwartzMap (smooth past Δ hf h)

theorem window_apply (y : Point 2) :
    window past Δ hf h y = |minkowski y y| ^ (Δ - 3) * f (point past y) := rfl

theorem window_inside {T : Set (Point 2)}
    (ht : ∀ x ∈ tsupport ⇑f, point past x ∈ T) :
    Inside T (window past Δ hf h) := by
  refine ⟨compact past Δ hf h, (value_support past Δ hf h).trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ht x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
end
