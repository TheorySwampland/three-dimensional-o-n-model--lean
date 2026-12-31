module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Jump
public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Limit
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Geometric
import Mathlib.Tactic

/-! The physical field is held fixed while all periods grow by powers
of two. The admissible lower threshold decreases, so one initial
choice of width works throughout the orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

open Stiffness.Slab (fieldStiffness)

private theorem dyadic (he : Even L.val) :
    Tendsto (fun n : ℕ => 2^n * L) atTop Shape.widths := by
  refine tendsto_inf.mpr ⟨tendsto_atTop.mpr fun R => ?_, tendsto_principal.mpr ?_⟩
  · filter_upwards [eventually_ge_atTop R.val] with n hn
    change R.val ≤ ((2^n * L : ℕ+).val)
    rw [PNat.mul_coe, PNat.pow_coe]
    exact hn.trans ((Nat.lt_two_pow_self : n < 2^n).le.trans (Nat.le_mul_of_pos_right _ L.pos))
  · exact Eventually.of_forall fun n => he.mul_left _

private theorem telescope {f : ℕ+ → ℝ} {v : ℝ} (he : Even L.val)
    (hf : Tendsto f Shape.widths (𝓝 v))
    (hj : ∀ R : ℕ+, L ≤ R → Even R.val →
      |f (2*R) - f R| ≤ 1/(R.val:ℝ) - 1/((2*R : ℕ+).val:ℝ)) :
    |f L - v| ≤ 1/(L.val:ℝ) := by
  rw [abs_sub_comm]
  refine le_of_tendsto' (((hf.comp (dyadic he)).sub_const (f L)).abs) fun n => ?_
  have ho := Shape.orbit_bound (w := fun R => R.val) (ε := 1) hj he n
  exact ho.2.2.trans (sub_le_self _ (by positivity))

theorem bulk_moment (hN : 2 ≤ N.val) (hβ : 0 < β) (hj : j ≠ 0) (M : ℕ) [NeZero M]
    (hs : Separated N β (bound M) h₀) (hδ : 0 < δ) (hd : δ < 1) :
    ∀ᶠ L in Shape.widths, ∀ h : ℝ, (L.val:ℝ)^(-2+δ) ≤ h → h ≤ h₀ → h ≤ 1 →
      ∀ i, |moment L M j β h i - fieldStiffness β 0 j h| ≤ 1/(L.val:ℝ) := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (Shape.eventually_width.mp
    (moment_jump hN hβ.le hj M hs hδ hd))
  filter_upwards [Shape.even, (eventually_ge_atTop Q).filter_mono Shape.widths_le]
    with L he hL h hl hu h₁ i
  have hp := Shape.width_pos L
  have hh := (Real.rpow_pos_of_pos hp _).trans_le hl
  refine telescope he (tendsto_moment hN hβ hj hh M i) fun R hr hR =>
    hQ R (hL.trans hr) hR h ?_ hu h₁ i
  have ha : (L.val:ℝ) ≤ R.val := Nat.cast_le.mpr hr
  exact (Real.rpow_le_rpow_of_nonpos hp ha (by linarith only [hd] : -2+δ ≤ 0)).trans hl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
