module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Bound

/-! Factorial bounds for two lists with a uniform gap between signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter NonGaussian
open Collision (State UnitFn)
open Collision.Cloud (site)
open Collision.Ring (spinUnit)
open Harmonic.Spatial (point)
open FirstZero.Return (Tail)

theorem Active.site_nonneg {ν : State} (hν : Active ν) (z : UnitFn) (n : ℕ) (P N : List Site) :
    0 ≤ site ν z n P N := hν.scaled_siteMoment_nonneg (spinUnit z n) P N

variable {ν : Path} {U : Tail}

theorem site_dist_bound_on {z : UnitFn} {δ : ℝ} (h : SeparatedBound ν z U) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in (U.val : Filter ℕ), ∀ P N : List Site,
      (∀ i ∈ P, ∀ j ∈ N, δ ≤ dist (point n i) (point n j)) →
        site (ν n) z n P N ≤ (P.length.factorial : ℝ) * M^P.length := by
  obtain ⟨M,hM,he⟩ := h.apart δ hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with n hn P N hgap
  refine (h.free n).scaled_siteMoment_le (spinUnit z n) P N hM.le ?_
  intro i hi j hj
  have hij := hgap i hi j hj
  apply hn (i-j)
  change δ ≤ ((2:ℝ)^n)⁻¹ * (‖i-j‖ + 1)
  rw [Harmonic.Spatial.point_dist, dist_eq_norm, div_eq_inv_mul] at hij
  exact hij.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
