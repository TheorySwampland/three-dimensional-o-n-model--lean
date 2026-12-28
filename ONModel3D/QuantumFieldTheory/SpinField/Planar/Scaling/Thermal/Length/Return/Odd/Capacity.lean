module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Capacity
import Mathlib.Tactic.FieldSimp

/-! One capacity constant for every layer and every point on
the returning path. The fixed shape is tested in the free state
of the current mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Filter NonGaussian QFTInfra.Foundation
open Collision (State UnitFn)
open Collision.Ring (Gauge Zone ProfileAt WithinAt avg cube link avg_const_mul avg_mono avg_le_of_forall)
open Harmonic.Spatial (point)

@[expose] def CapacityAt (ν : Path) (z : UnitFn) (Γ : Gauge) (C M : ℝ) : Prop :=
  0 < M ∧ ∀ {r : ℝ} {D : Zone}, ProfileAt Γ C r D →
    ∀ᶠ n : ℕ in Γ.net, ∀ t : ℝ, WithinAt (ν n) z Γ M n r D t

variable {ν : State} {z : UnitFn} {Γ : Gauge} {Δ C R r : ℝ} {D : Zone} {n : ℕ}

private theorem sum_link (h : ProfileAt Γ C r D) (hν : Active ν)
    (hC : 0 < C) (hR : 0 < R) (hd : ∀ x ∈ D.sites n, point n x ∈ D.region)
    {i : Site} (hr : avg n D.center D.width (link ν z n i) ≤ R * Γ.rate D.width) :
    D.sum n (link ν z n i) ≤ R * C ^ 2 := by
  have hp := Γ.pos h.pos
  calc
    _ ≤ C / Γ.rate r * avg n D.center D.width (link ν z n i) := by
      rw [← avg_const_mul]
      refine avg_mono fun x hx => mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hp).mpr (h.shape _ (hd x hx)).2) ?_
      exact mul_nonneg (sq_nonneg _) (hν.twoPoint_nonneg _)
    _ ≤ C / Γ.rate r * (R * (C * Γ.rate r)) :=
      mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left h.size hR.le))
        (div_nonneg hC.le hp.le)
    _ = _ := by field_simp

/-- The only spatial inputs are positivity of the free two-point function
and a center-independent averaged row bound at each fixed radius. -/
theorem hcap_of_row_at {ν : Path} (hν : ∀ n, Active (ν n)) (hC : 0 < C) (hR : 0 < R)
    (hrow : ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in Γ.net,
      ∀ x : Point 2, ∀ i ∈ cube n x r, avg n x r (link (ν n) z n i) ≤ R * Γ.rate r) :
    CapacityAt ν z Γ C (1024 * C + R * C ^ 2) := by
  refine ⟨by positivity, ?_⟩
  intro r D hp
  filter_upwards [(D.in_region hp.width).filter_mono Γ.late, hrow D.width hp.width] with n hd hr t
  have hs (i) (hi : i ∈ D.sites n) : 0 ≤ D.shape (point n i) :=
    (hp.shape _ (hd i hi)).1
  refine ⟨D.dose_signed z t hs, ?_, ?_⟩
  · have hsum : D.sum n (fun _ => Γ.rate r) ≤ C :=
      avg_le_of_forall fun i hi => (hp.shape _ (hd i hi)).2
    rw [D.abs_dose z t hs, D.sum_units_at]
    calc
      _ ≤ 1024 * |t| * C := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1024 * C * |t| := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  · rw [D.abs_dose z t hs]
    intro i hi
    have hmem := D.dose_support_subset z n |t| (Finsupp.mem_support_iff.mpr hi)
    rw [D.sum_edge, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((sum_link hp (hν n) hC hR hd (hr D.center i hmem)).trans
        (le_add_of_nonneg_left (by positivity))) (abs_nonneg _)

theorem exists_capacity_at {ν : Path} (h : Control ν z Γ) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℝ, CapacityAt ν z Γ C M := by
  obtain ⟨R,hR,hr⟩ := h.row
  exact ⟨_,hcap_of_row_at h.free hC hR hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
