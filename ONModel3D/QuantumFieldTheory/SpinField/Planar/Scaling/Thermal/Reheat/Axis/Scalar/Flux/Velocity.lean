module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Equation
import Mathlib.Tactic.Ring

/-! A compact solenoidal velocity agrees with translation near
one insertion. Its antisymmetric potential is available for the
local Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter QFTInfra.Foundation
open Stress.Fixed.Gap.Visitor.Global (scaled scaled_smooth scaled_support scaled_compact window_one)
open Stress.WardFlux.Single (Killing)
open scoped ContDiff Topology

def velocityPotential (p : Point 2) (s : ℝ) (i j : Fin 3) (x : Point 2) : ℝ :=
  ((1:ℝ)/2 * ((x i-p i) * p j - p i * (x j-p j))) * scaled p s x

def velocity (p : Point 2) (s : ℝ) (j : Fin 3) (x : Point 2) : ℝ :=
  ∑ i, fderiv ℝ (velocityPotential p s i j) x (Rotation.axis i)

theorem velocityPotential_skew (p : Point 2) (s : ℝ) (i j : Fin 3) :
    velocityPotential p s i j = -velocityPotential p s j i := by
  funext x
  simp only [velocityPotential, Pi.neg_apply]
  ring

theorem velocityPotential_smooth (p : Point 2) (s : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (velocityPotential p s i j) := by
  have h := scaled_smooth p s
  unfold velocityPotential
  fun_prop

theorem velocity_smooth (p : Point 2) (s : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ (velocity p s j) := by
  unfold velocity
  exact ContDiff.sum fun i _ => Killing.smooth_along (velocityPotential_smooth p s i j) i

theorem velocity_support (p : Point 2) (s : ℝ) (j : Fin 3) :
    tsupport (velocity p s j) ⊆ tsupport (scaled p s) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : x ∉ tsupport (fun z => fderiv ℝ (velocityPotential p s i j) z (Rotation.axis i)) :=
    fun hm => hn (tsupport_mul_subset_right (tsupport_fderiv_apply_subset ℝ (Rotation.axis i) hm))
  exact image_eq_zero_of_notMem_tsupport
    (f := fun z => fderiv ℝ (velocityPotential p s i j) z (Rotation.axis i)) hi

theorem velocity_compact (p : Point 2) {s : ℝ} (hs : 0 < s) (j : Fin 3) :
    HasCompactSupport (velocity p s j) :=
  (scaled_compact p hs).isCompact.of_isClosed_subset (isClosed_tsupport _) (velocity_support p s j)

theorem velocity_divergence (p : Point 2) (s : ℝ) (x : Point 2) :
    (∑ j, fderiv ℝ (velocity p s j) x (Rotation.axis j)) = 0 := by
  let D (i j : Fin 3) := Killing.along j (Killing.along i (velocityPotential p s i j)) x
  have hswap (i j : Fin 3) : D i j = -D j i := by
    have hneg (k : Fin 3) (f : Point 2 → ℝ) : Killing.along k (-f) = -Killing.along k f := by
      funext y
      simp only [Killing.along, fderiv_neg, neg_apply, Pi.neg_apply]
    dsimp only [D]
    rw [Killing.along_comm (velocityPotential_smooth p s i j),
      velocityPotential_skew p s i j, hneg, hneg]
    rfl
  have hsum (j : Fin 3) : fderiv ℝ (velocity p s j) x (Rotation.axis j) = ∑ i, D i j := by
    change fderiv ℝ (fun z => ∑ i, Killing.along i (velocityPotential p s i j) z)
      x (Rotation.axis j) = _
    rw [fderiv_fun_sum (fun i _ =>
      (Killing.smooth_along (velocityPotential_smooth p s i j) i).differentiable (by simp) x),
      sum_apply]
    rfl
  simp only [hsum]
  have hz : (∑ j, ∑ i, D i j) = -(∑ j, ∑ i, D i j) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hswap i j
  linarith only [hz]

theorem velocity_inner {p x : Point 2} {s : ℝ} (hs : 0 < s) (hx : radius (x-p) < s)
    (j : Fin 3) : velocity p s j x = p j := by
  have hlocal (i : Fin 3) : velocityPotential p s i j =ᶠ[𝓝 x]
      fun z => (1:ℝ)/2 * ((z i-p i) * p j - p i * (z j-p j)) := by
    filter_upwards [window_one hs hx] with z hz
    change scaled p s z = 1 at hz
    rw [velocityPotential, hz, mul_one]
  have hcoord (i : Fin 3) :=
    (hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (p i)
  have hder (i : Fin 3) :
      fderiv ℝ (velocityPotential p s i j) x (Rotation.axis i) =
        (p j - p i * (Rotation.axis i : Point 2) j)/2 := by
    have hd := (((hcoord i).mul_const (p j)).fun_sub
      ((hcoord j).const_mul (p i))).const_mul ((1:ℝ)/2)
    rw [(hlocal i).fderiv_eq, hd.fderiv]
    simp only [smul_apply, smul_eq_mul, sub_apply, ContinuousLinearMap.proj_apply]
    rw [show (Rotation.axis i : Point 2) i = 1 by simp [Rotation.axis]]
    ring
  have hdiag : (∑ i : Fin 3, p i * (Rotation.axis i : Point 2) j) = p j := by
    simp [Rotation.axis, Pi.single_apply, mul_ite]
  have hconst : (∑ _i : Fin 3, p j) = 3 * p j := by simp
  simp only [velocity, hder, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, hdiag, hconst]
  ring

theorem velocity_outer {p x : Point 2} {s : ℝ} (hs : 0 < s) (hx : 2*s < radius (x-p))
    (j : Fin 3) : velocity p s j x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm =>
    hx.not_ge (scaled_support p hs (velocity_support p s j hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
