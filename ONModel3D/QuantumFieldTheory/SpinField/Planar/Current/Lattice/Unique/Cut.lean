module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Charge

/-!
# Freezing a test function at finitely many cubes

A test function is replaced near every cube by its value at the center. The
cubes are far apart on the scale of their size, so the gradient stays
bounded by a constant of the original function. Far from the cubes nothing
changes, and a symmetric arrangement keeps the symmetry of the function.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {m : ℕ} {c : Fin m → Point 2} {r t : ℝ} {ζ : RealTest}


/-- A symmetric bump, equal to one on the cube of half-size 4.4 and zero
outside the cube of half-size 4.8. -/
theorem exists_symmetric_bump : ∃ ψ : RealTest, HasCompactSupport ⇑ψ ∧ (∀ x, 0 ≤ ψ x) ∧
    (∀ x, ψ x ≤ 1) ∧ (∀ x, ‖x‖ < 22 / 5 → ψ x = 1) ∧ (∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) ∧
    ∀ x, ψ (flip 0 x) = ψ x := by
  obtain ⟨g, hg, hs, h₀, h₁, hone⟩ := exists_plateau (isCompact_closedBall (0 : Point 2) (22 / 5))
    (Metric.isOpen_ball (x := (0 : Point 2)) (ε := 24 / 5))
    (Metric.closedBall_subset_ball (by norm_num))
  have hn (x : Point 2) : ‖flip 0 x‖ = ‖x‖ := by
    simp only [Pi.norm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ => ?_
    by_cases h : i = 0
    · subst i
      simp [flip]
    · simp [flip, h]
  have hin (x : Point 2) (hx : ‖x‖ < 22 / 5) : g x = 1 :=
    hone.self_of_nhdsSet x (mem_closedBall_zero_iff.mpr hx.le)
  have hout (x : Point 2) (hx : 24 / 5 ≤ ‖x‖) : g x = 0 := by
    by_contra hne
    exact (mem_ball_zero_iff.mp (hs (subset_tsupport _ hne))).not_ge hx
  refine ⟨(1 / 2 : ℝ) • (g + flipTest 0 g), ?_, fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · exact (hg.add (flipTest_compact 0 hg)).comp_left (g := fun y : ℝ => (1 / 2 : ℝ) * y) (mul_zero _)
  · change 0 ≤ (1 / 2 : ℝ) * (g x + g (flip 0 x))
    linarith only [h₀ x, h₀ (flip 0 x)]
  · change (1 / 2 : ℝ) * (g x + g (flip 0 x)) ≤ 1
    linarith only [h₁ x, h₁ (flip 0 x)]
  · change (1 / 2 : ℝ) * (g x + g (flip 0 x)) = 1
    rw [hin x hx, hin _ ((hn x).trans_lt hx)]
    norm_num
  · change (1 / 2 : ℝ) * (g x + g (flip 0 x)) = 0
    rw [hout x hx, hout _ (hx.trans_eq (hn x).symm)]
    norm_num
  · change (1 / 2 : ℝ) * (g (flip 0 x) + g (flip 0 (flip 0 x))) = (1 / 2 : ℝ) * (g x + g (flip 0 x))
    rw [flip_flip, add_comm]

/-- The bump of one cube. -/
@[expose] def bump (ψ : RealTest) (r : ℝ) (p x : Point 2) : ℝ := ψ (r⁻¹ • (x - p))

/-- The function frozen at the centers of the cubes. -/
@[expose] def frozen (ψ : RealTest) (ζ : RealTest) (r : ℝ) (c : Fin m → Point 2) (x : Point 2) : ℝ :=
  ζ x + ∑ i, (ζ (c i) - ζ x) * bump ψ r (c i) x

/-- The conditions on the arrangement of the cubes. -/
structure Arranged (r t : ℝ) (c : Fin m → Point 2) : Prop where
  positive : 0 < r
  layer : ∀ i, |c i 0| + 5 * r ≤ t
  separate : ∀ i j, i ≠ j → 10 * r ≤ ‖c i - c j‖

section

variable {ψ : RealTest} (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0)

include hout

theorem bump_zero (hr : 0 < r) {p x : Point 2} (h : 24 / 5 * r ≤ ‖x - p‖) : bump ψ r p x = 0 := by
  apply hout
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul, le_div_iff₀ hr]
  exact h

/-- At most one cube is active at a point. -/
theorem frozen_near (hc : Arranged r t c) {i : Fin m} {x : Point 2} (hx : ‖x - c i‖ < 5 * r) :
    frozen ψ ζ r c x = ζ x + (ζ (c i) - ζ x) * bump ψ r (c i) x := by
  rw [frozen, Finset.sum_eq_single i]
  · intro j _ hj
    rw [bump_zero hout hc.positive, mul_zero]
    have h₁ := hc.separate i j hj.symm
    have h₂ := norm_sub_le (x - c j) (x - c i)
    rw [show x - c j - (x - c i) = c i - c j by abel] at h₂
    linarith only [h₁, h₂, hx, hc.positive]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem frozen_far (hc : Arranged r t c) {x : Point 2} (hx : ∀ i, 24 / 5 * r ≤ ‖x - c i‖) :
    frozen ψ ζ r c x = ζ x := by
  rw [frozen, Finset.sum_eq_zero fun i _ => ?_, add_zero]
  rw [bump_zero hout hc.positive (hx i), mul_zero]

/-- The cubes do not reach the outside of the layer. -/
theorem frozen_outside (hc : Arranged r t c) {x : Point 2} (hx : t ≤ |x 0|) :
    frozen ψ ζ r c x = ζ x := by
  refine frozen_far hout hc fun i => ?_
  have h₁ := norm_le_pi_norm (x - c i) 0
  rw [Pi.sub_apply, Real.norm_eq_abs] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (x 0) (c i 0)
  linarith only [h₁, h₂, hx, hc.layer i, hc.positive]

end

theorem frozen_center {ψ : RealTest} (hin : ∀ x, ‖x‖ < 22 / 5 → ψ x = 1)
    (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) (hc : Arranged r t c) {i : Fin m} {x : Point 2}
    (hx : ‖x - c i‖ < 22 / 5 * r) : frozen ψ ζ r c x = ζ (c i) := by
  have hr := hc.positive
  rw [frozen_near hout hc (by linarith only [hx, hr]), show bump ψ r (c i) x = 1 from hin _ (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul, div_lt_iff₀ hr]
    exact hx)]
  ring

theorem frozen_smooth (ψ ζ : RealTest) (r : ℝ) (c : Fin m → Point 2) :
    ContDiff ℝ (⊤ : ℕ∞) (frozen ψ ζ r c) := by
  unfold frozen bump
  refine (ζ.smooth ⊤).add (ContDiff.sum fun i _ => ?_)
  exact (contDiff_const.sub (ζ.smooth ⊤)).mul
    ((ψ.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul _))

theorem frozen_flip {ψ : RealTest} (hψ : ∀ x, ψ (flip 0 x) = ψ x) (hζ : ∀ x, ζ (flip 0 x) = ζ x)
    (e : Equiv.Perm (Fin m)) (he : ∀ i, c (e i) = flip 0 (c i)) (x : Point 2) :
    frozen ψ ζ r c (flip 0 x) = frozen ψ ζ r c x := by
  rw [frozen, frozen, hζ, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : bump ψ r (flip 0 (c i)) (flip 0 x) = bump ψ r (c i) x := by
    rw [bump, bump, ← flip_sub, ← hψ (r⁻¹ • (x - c i))]
    congr 1
    exact ((flipEquiv 0).map_smul r⁻¹ (x - c i)).symm
  rw [he, hζ, hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
