module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Threshold

/-! The shell variation bounds the terminal observable
at every sufficiently large real separation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Compact (productControl)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Delete.Exterior

theorem estimate (ht : Current.BoundedTwist) {M : ℝ} (hm : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ᶠ ρ : ℝ in atTop,
      ∀ {l : Filter ℕ} {X : ℕ → Observable} {r : ℕ → ℕ} {G : Shell.Slots → ℝ → ℝ}
        {U L : ℝ}, 0 ≤ U → 0 ≤ L → Priced l r X U →
          Shell.Measurements l X r ρ M L G → |G [] 1| ≤ C * U * L := by
  obtain ⟨A, hA, ha⟩ := Shell.active
  obtain ⟨D, hD, hd⟩ := cost_inner ht
  obtain ⟨F, hF, hf⟩ := productControl NonGaussian.Threshold.free_at_chi ht
  let := Shell.area_finite
  obtain ⟨B, K, hg⟩ := Packing.geometry (E := Point 2)
    (by simp [QFTInfra.Foundation.Point]) Shell.area_le Shell.fraction_pos Shell.fraction_le
  let J := A * (max F D * M) * Packing.rate Shell.fraction B K
  refine ⟨2 * D^2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * J)]
    with ρ hρ hJ
  intro l X r G U L hu hl hx h
  have hp := zero_lt_one.trans_le hρ
  have he : A / ρ * (max F D * M) * Packing.rate Shell.fraction B K ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hp]
    change J ≤ (1 / 2) * ρ
    linarith
  have hv := h.variation (fun t ht s => ha ρ hρ t ht s Shell.area)
  have hb := hv.estimate hf hF hd hD hu hm hl hx hg (div_nonneg hA.le hp.le) he
  rw [Shell.extend_eq Shell.empty_inside] at hb
  exact hb.trans_eq (by ring)

/-- The same terminal bound from the lattice probes and the conserved
charges. Readiness of the shell flow holds on the entire final range. -/
theorem estimate_charges (ht : Current.BoundedTwist) {M : ℝ} (hm : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ᶠ ρ : ℝ in atTop,
      ∀ {l : Filter ℕ} {X : ℕ → Observable} {r : ℕ → ℕ} {G : Shell.Slots → ℝ → ℝ}
        {U L : ℝ}, 0 ≤ U → 0 ≤ L → Priced l r X U →
          Shell.Flux.Probes l X r M L G → Shell.Flux.Charges ρ G → |G [] 1| ≤ C * U * L := by
  obtain ⟨C, hC, hc⟩ := estimate ht hm
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, eventually_gt_atTop (120 : ℝ), Shell.Flow.ready] with ρ hρ hlarge hready
  intro l X r G U L hu hl hx hp hq
  exact hρ hu hl hx ⟨hp.start, hp.sample, hq.ward ht hlarge hready⟩
