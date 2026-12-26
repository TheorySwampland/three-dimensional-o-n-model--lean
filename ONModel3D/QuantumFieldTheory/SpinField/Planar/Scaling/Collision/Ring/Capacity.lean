module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row
import Mathlib.Tactic.FieldSimp

/-! Convert the row estimate on unweighted cubes into one common
capacity for all positive profiles. The mesh threshold may depend on
the profile and radius, and works for every signed dose at once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian QFTInfra.Foundation Replica
open Harmonic.Spatial (point)

theorem Zone.sum_edge (D : Zone) (ν : State) (z : UnitFn) (n : ℕ) (t : ℝ) (i : Site) :
    (∑ x ∈ (D.dose z n t).support, Free.edge ν i x * D.dose z n t x) =
      t * D.sum n (link ν z n i) := by
  simp only [mul_comm (Free.edge ν i _) (D.dose z n t _)]
  rw [D.sum_dose z n t (Free.edge ν i)]
  change _ = t * D.sum n (fun x => spinUnit z n ^ 2 * Free.edge ν i x)
  rw [D.sum_const_mul, mul_assoc]

theorem Zone.sum_units_at (D : Zone) (z : UnitFn) (Γ : Gauge) (n : ℕ) (r t : ℝ) :
    (∑ i ∈ (D.dose z n t).support, D.dose z n t i * leftUnit z n * rightUnitAt z Γ n r) =
      1024 * t * D.sum n (fun _ => Γ.rate r) := by
  have hu : spinUnit z n ^ 2 * (leftUnit z n * rightUnitAt z Γ n r) = 1024 * Γ.rate r := by
    have hp := spinUnit_pos z n
    unfold rightUnitAt leftUnit
    field_simp
    ring
  simp only [mul_assoc (D.dose z n t _) (leftUnit z n)]
  rw [D.sum_dose z n t (fun _ => leftUnit z n * rightUnitAt z Γ n r),
    D.sum_const n (leftUnit z n * rightUnitAt z Γ n r), D.sum_const n (Γ.rate r)]
  linear_combination t * D.sum n (fun _ => 1) * hu

variable {ν : State} {z : UnitFn} {Γ : Gauge} {Δ C R r : ℝ} {D : Zone} {n : ℕ}

private theorem ProfileAt.sum_link (h : ProfileAt Γ C r D) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hR : 0 < R) (hd : ∀ x ∈ D.sites n, point n x ∈ D.region)
    {i : Site} (hr : avg n D.center D.width (link ν z n i) ≤ R * Γ.rate D.width) :
    D.sum n (link ν z n i) ≤ R * C ^ 2 := by
  have hp := Γ.pos h.pos
  calc
    _ ≤ C / Γ.rate r * avg n D.center D.width (link ν z n i) := by
      rw [← avg_const_mul]
      refine avg_mono fun x hx => mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hp).mpr (h.shape _ (hd x hx)).2) ?_
      exact mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg hν _)
    _ ≤ C / Γ.rate r * (R * (C * Γ.rate r)) :=
      mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left h.size hR.le))
        (div_nonneg hC.le hp.le)
    _ = _ := by field_simp

/-- The only spatial inputs are positivity of the free two-point function
and a center-independent averaged row bound at each fixed radius. -/
theorem hcap_of_row_at (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hR : 0 < R)
    (hrow : ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in Γ.net,
      ∀ x : Point 2, ∀ i ∈ cube n x r, avg n x r (link ν z n i) ≤ R * Γ.rate r) :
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
      ((hp.sum_link hν hC hR hd (hr D.center i hmem)).trans
        (le_add_of_nonneg_left (by positivity))) (abs_nonneg _)

theorem exists_capacity_at (h : Control ν z Γ) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℝ, CapacityAt ν z Γ C M := by
  obtain ⟨R,hR,hr⟩ := h.row
  exact ⟨_,hcap_of_row_at h.free hC hR hr⟩

theorem Zone.sum_units (D : Zone) (z : UnitFn) (Δ : ℝ) (n : ℕ) (r t : ℝ) :
    (∑ i ∈ (D.dose z n t).support, D.dose z n t i * leftUnit z n * rightUnit z Δ n r) =
      1024 * t * D.sum n (fun _ => factor Δ r) :=
  D.sum_units_at z (homogeneous Δ) n r t

theorem hcap_of_row (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hR : 0 < R)
    (hrow : ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop,
      ∀ x : Point 2, ∀ i ∈ cube n x r, avg n x r (link ν z n i) ≤ R * factor Δ r) :
    Capacity ν z Δ C (1024 * C + R * C ^ 2) :=
  (hcap_of_row_at (Γ := homogeneous Δ) hν hC hR hrow).original

theorem exists_capacity (h : Regular ν z Δ) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℝ, Capacity ν z Δ C M := by
  obtain ⟨R, hR, hr⟩ := row_bound h
  exact ⟨_, hcap_of_row h.free hC hR hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
