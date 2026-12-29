module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Box.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Ring

/-! The lattice field budget on a large annulus is paid by a fixed
positive floor in the sampled continuum field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Floor

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {K δ : ℝ} {u : ℕ → ℕ}

private theorem unit_le (hν : IsFreeBoundaryState betaChi ν) {s q r : ℕ}
    (hq : 0 < q) (hr : q*s ≤ r) :
    (q : ℝ) * Report.unit ν s ≤ Report.unit ν r := by
  have hsub : s ≤ r := (Nat.le_mul_of_pos_left _ hq).trans hr
  apply le_of_sq_le_sq _ (show 0 ≤ Report.unit ν r from Real.sqrt_nonneg _)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hpow : (q : ℝ)^2 * (s : ℝ)^3 ≤ (r : ℝ)^3 := by
    calc
      _ ≤ (q : ℝ)^3 * (s : ℝ)^3 := by
        rw [pow_succ (q : ℝ) 2]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hq') (by positivity)
      _ = ((q : ℝ) * (s : ℝ))^3 := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _
  have hu (t : ℕ) : (Report.unit ν t)^2 = (t:ℝ)^3 * boxSum ν t :=
    Real.sq_sqrt (mul_nonneg (by positivity) (Threshold.boxSum_pos hν t).le)
  rw [mul_pow, hu s, hu r, ← mul_assoc]
  exact mul_le_mul hpow (Threshold.boxSum_mono hν hsub) (Threshold.boxSum_pos hν s).le
    (by positivity)

theorem budget (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (c : Spacing) (hu : ∀ j, 0 < u j) (ht : Tendsto u atTop atTop) (hK : 0 < K) (hδ : 0 < δ) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∃ q : ℕ, 2 ≤ q ∧ ∀ᶠ j in atTop, ∀ r : ℕ, q*u j ≤ r →
      K / Report.unit ν r ≤ δ * ((mesh (u j)).val^3 * (z (mesh (u j))).val) := by
  intro z
  obtain ⟨L,U,hL,_,hcal⟩ := calibration hν hS hp c
  obtain ⟨q,hq⟩ := exists_nat_ge (max (2:ℝ) (K*L/δ))
  have hq₂ : 2 ≤ q := by exact_mod_cast (le_max_left (2:ℝ) (K*L/δ)).trans hq
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : K*L ≤ δ * (q:ℝ) :=
    (div_le_iff₀' hδ).mp ((le_max_right (2:ℝ) (K*L/δ)).trans hq)
  refine ⟨q,hq₂,?_⟩
  filter_upwards [hcal u hu ht] with j hj r hr
  calc
    K / Report.unit ν r ≤ K / ((q:ℝ) * Report.unit ν (u j)) :=
      div_le_div_of_nonneg_left hK.le (mul_pos hq₀ (Report.unit_pos hν (hu j)))
        (unit_le hν (by omega) hr)
    _ = (K/(q:ℝ)) * (Report.unit ν (u j))⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
    _ ≤ (K/(q:ℝ)) * (L * Report.scale z (u j)) :=
      mul_le_mul_of_nonneg_left hj.1 (div_nonneg hK.le hq₀.le)
    _ = ((K*L)/(q:ℝ)) * Report.scale z (u j) := by ring
    _ ≤ δ * Report.scale z (u j) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hq₀).mpr hb) (Report.scale_pos _ _).le

variable {n q : ℕ} {Λ : Finset Site} {f : RealTest}

private theorem sample_norm (hu : 0 < n) (x : Site) :
    ‖OrderedPhase.samplePoint (inverseMesh (mesh n)) x‖ = ‖x‖ / (n:ℝ) := by
  have h : ‖OrderedPhase.samplePoint (inverseMesh (mesh n)) x‖ = (mesh n).val * ‖x‖ := by
    rw [samplePoint_inverseMesh]
    exact norm_sample_site (mesh n) x
  rw [h, mesh_val hu, div_eq_mul_inv, mul_comm]

private theorem sample_le (hu : 0 < n) {x : Site} (hx : x ∈ box (q*n)) :
    ‖OrderedPhase.samplePoint (inverseMesh (mesh n)) x‖ ≤ (q:ℝ) := by
  rw [sample_norm hu, div_le_iff₀ (Nat.cast_pos.mpr hu)]
  simpa only [Nat.cast_mul] using mem_box_norm.mp hx

theorem support (z : Collision.UnitFn) (hu : 0 < n) (hD : 2 ≤ q)
    (hf : ∀ x, 2 < ‖x‖ → f x = 0) (i : ↥Λ) (hi : i.val ∉ box (q*n)) :
    Probe.Box.weights z (mesh n) Λ f i = 0 := by
  have hq : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast hD
  have hs : (q:ℝ) < ‖OrderedPhase.samplePoint (inverseMesh (mesh n)) i.val‖ := by
    rw [sample_norm hu, lt_div_iff₀ (Nat.cast_pos.mpr hu), ← Nat.cast_mul]
    exact lt_of_not_ge fun he => hi (mem_box_norm.mpr he)
  rw [Probe.Box.weights, hf _ (hq.trans_lt hs), mul_zero]

theorem value (z : Collision.UnitFn) (hu : 0 < n)
    (hf : ∀ x, ‖x‖ ≤ (q:ℝ) → δ ≤ f x) (i : ↥Λ) (hi : i.val ∈ box (q*n)) :
    δ * ((mesh n).val^3 * (z (mesh n)).val) ≤ Probe.Box.weights z (mesh n) Λ f i := by
  rw [Probe.Box.weights, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hf _ (sample_le hu hi)) (Report.scale_pos z n).le

theorem zero (z : Collision.UnitFn) (hu : 0 < n)
    (hf : ∀ x, ‖x‖ ≤ (q:ℝ) → f x = 0) (i : ↥Λ) (hi : i.val ∈ box (q*n)) :
    Probe.Box.weights z (mesh n) Λ f i = 0 := by
  rw [Probe.Box.weights, hf _ (sample_le hu hi), mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Floor
end
