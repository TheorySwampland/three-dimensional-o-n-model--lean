module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Force
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A scalar of degree three controls the limiting axial lattice
gradient by its unperturbed two-point coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Real Stress.Fixed Peak.Wall.Width
open WallFilter (grad)
open Thermal.Exclusion.Detection.Mixing (borel)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E → H} {U : H}
    {ι : Type*} {u : Ultrafilter ι} {N q : ι → ℕ} {R : ι → ℝ}
    {C : Frame P (u : Filter ι)} {X : ι → Observable}

theorem output_power_norm {t : ℝ} (ht : 0 < t) :
    ‖output J l p t ((t ^ 3)⁻¹ • U)‖ = (t ^ 3)⁻¹ * ‖output J l p 1 U‖ := by
  rw [output_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp only [output, LinearIsometryEquiv.norm_map]

theorem Label.gradient_bound (h : Label C N j J l p X 3 U) (hj : ∀ x, ‖j x‖ = ‖x‖)
    (h₀ : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hR : Tendsto (fun i => R i / N i) u (𝓝 1)) (hX : PowerPrice u N X 3)
    (hq : Tendsto (fun i => (q i : ℝ) / N i) u (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, ‖borel (q i) (grad (R i) (X i) 2)‖ ≤ 4 * ‖output J l p 1 U‖ + ε := by
  obtain ⟨B, hB, hp⟩ := hX
  have hr : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨D, hD, hsec⟩ := secant_budget h₀ hn (radius_limit hn hr) hr (by norm_num) hR
    (div_pos hB (pow_pos hr 3)) (hp _ hr) hq
  let δ := ε / 2 / D
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a, b, c, ha, hb, hc, hclose⟩ := hsec _ hd
  obtain ⟨x, hx, h₁⟩ := h.unit
  obtain ⟨y, hy, h₂⟩ := h.read (1 + δ) (by positivity)
  obtain ⟨z, hz, h₃⟩ := h.read (1 + δ / 2) (by positivity)
  have he := reading_middle hn (radius_limit hn hr) one_pos (by norm_num) hd
    (hp _ hr) h₁ h₂ h₃
  have hy' : ‖y‖ = ((1 + δ) ^ 3)⁻¹ * ‖x‖ := by
    rw [← hj, ← hj x, hy, hx, output_power_norm (by positivity)]
  have hz' : ‖z‖ = ((1 + δ / 2) ^ 3)⁻¹ * ‖x‖ := by
    rw [← hj, ← hj x, hz, hx, output_power_norm (by positivity)]
  have hm := secant_distance (h₁ a ha) (h₂ b hb) hc 0
  simp only [map_zero, dist_zero_right] at hm
  have hd' : ‖δ⁻¹ • (x - y)‖ < 4 * ‖output J l p 1 U‖ + ε / 2 := by
    rw [← hx, hj]
    exact (secant_norm hd he hy' hz').trans_lt
      (lt_add_of_pos_right _ (half_pos hε))
  have hδ : D * δ = ε / 2 := by unfold δ; field_simp
  filter_upwards [hclose, hm.eventually_le_const hd'] with i hi hj
  rw [dist_eq_norm, hδ] at hi
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hi hj).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
