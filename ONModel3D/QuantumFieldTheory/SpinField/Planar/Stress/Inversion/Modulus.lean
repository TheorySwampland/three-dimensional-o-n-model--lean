module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Angular

/-! A local estimate sufficient for changing from the actual inverted
pair to its tangent configuration. The radial increment is relative to
the width. Each of the three geometric errors is of order h². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

variable {P : Pairing} {x u : Point 2} {h : ℝ}

def displacement (x u : Point 2) (t : ℝ) (z v : Point 2) (r : ℝ) : ℝ :=
  ‖z - x‖ + ‖v - u‖ + |r / t - 1|

/-- The Lipschitz constant of the normalized pair in the center, direction
and relative width is o(t). No derivative of a limiting kernel is needed. -/
def ModulusAt (P : Pairing) (x : Point 2) : Prop :=
  ∀ u : Point 2, radius u = 1 → ∃ (δ : ℝ) (ω : ℝ → ℝ), 0 < δ ∧
    Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (z v : Point 2) (r : ℝ), radius v = 1 → 0 < r →
      displacement x u t z v r < δ →
      |P z v r - P x u t| ≤ t * ω t * displacement x u t z v r

def Modulus (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ModulusAt (pair G Δ l y) x

/-- A weaker test only compares the two specific configurations along the
inversion path. -/
def Along (P : Pairing) (x u : Point 2) : Prop :=
  Tendsto (fun h =>
      (P (center x u h) (orient x u h) (width x u h) -
        P (inversion x) ((reflection x).mulVec u) (h / radius x ^ 2)) / (2 * h) ^ 3)
    (𝓝[>] 0) (𝓝 0)

def error (x u : Point 2) (h : ℝ) : ℝ :=
  ‖centerError x u h‖ + ‖orientError x u h‖ + |widthError x u h|

theorem continuousAt_error (hx : x ≠ 0) (u : Point 2) : ContinuousAt (error x u) 0 :=
  ((continuousAt_centerError hx u).norm.add (continuousAt_orientError hx u).norm).add
    (continuousAt_widthError hx u).abs

theorem displacement_eq (hx : x ≠ 0) (hu : radius u = 1)
    (hh : 0 < h) (hp : 0 < product x u h) :
    displacement (inversion x) ((reflection x).mulVec u) (h / radius x ^ 2)
        (center x u h) (orient x u h) (width x u h) = h ^ 2 * error x u h := by
  have hr := radius_pos hx
  have hw : width x u h / (h / radius x ^ 2) - 1 = h ^ 2 * widthError x u h := by
    rw [width_shift hx hu hp, mul_div_cancel_left₀ _ (by positivity), add_sub_cancel_left]
  rw [displacement, hw, center_shift hx hu hp, orient_shift hx hu hp, norm_smul,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg h), error]
  ring

theorem halfWidth_tendsto (hx : x ≠ 0) :
    Tendsto (fun h : ℝ => h / radius x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  have hr := radius_pos hx
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h0.div_const (radius x ^ 2)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_pos hh (sq_pos_of_pos hr)

theorem along_of_modulus (hx : x ≠ 0) (hu : radius u = 1) (hm : ModulusAt P (inversion x)) :
    Along P x u := by
  have hr := radius_pos hx
  have hq : radius ((reflection x).mulVec u) = 1 := (radius_reflected hx u).trans hu
  obtain ⟨δ, ω, hδ, hω, hb⟩ := hm _ hq
  have ht := halfWidth_tendsto hx
  have hE := (continuousAt_error hx u).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd := (h0.pow 2).mul hE
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at hd
  have hlim := ((hω.comp ht).mul hE).div_const (8 * radius x ^ 2)
  rw [zero_mul, zero_div] at hlim
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin, eventually_ne hx u, ht.eventually hb,
    hd.eventually_lt_const hδ] with h hh hn hbound hsmall
  change 0 < h at hh
  have hp := product_pos hn.1 hn.2
  have hdisp := displacement_eq hx hu hh hp
  have hu' := orient_unit hu hh hn.1 hn.2
  have hr' : 0 < width x u h := div_pos hh hp
  have hs := hbound _ _ _ hu' hr' (hdisp.trans_lt hsmall)
  rw [hdisp] at hs
  simp only [Function.comp_apply, abs_div, abs_of_pos (show 0 < (2 * h) ^ 3 by positivity)]
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (2 * h) ^ 3)).trans_eq ?_
  field_simp
  ring

/-- The magnetic exponent bound 2Δ > 1 suffices for an O(t^(2Δ))
variation estimate, with constants depending on the configuration. -/
theorem modulus_of_power {Δ : ℝ} (hd : 1 / 2 < Δ)
    (h : ∀ u : Point 2, radius u = 1 → ∃ δ C : ℝ, 0 < δ ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (z v : Point 2) (r : ℝ), radius v = 1 → 0 < r →
        displacement x u t z v r < δ →
        |P z v r - P x u t| ≤ C * t ^ (2 * Δ) * displacement x u t z v r) :
    ModulusAt P x := by
  intro u hu
  obtain ⟨δ, C, hδ, hb⟩ := h u hu
  have he : 0 < 2 * Δ - 1 := by linarith
  refine ⟨δ, fun t => C * t ^ (2 * Δ - 1), hδ, ?_, ?_⟩
  · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Real.zero_rpow he.ne', mul_zero] using
      (h0.rpow_const (p := 2 * Δ - 1) (Or.inr he.le)).const_mul C
  · filter_upwards [self_mem_nhdsWithin, hb] with t ht ht'
    change 0 < t at ht
    have hp : t * (C * t ^ (2 * Δ - 1)) = C * t ^ (2 * Δ) := by
      rw [Real.rpow_sub ht, Real.rpow_one]
      field_simp
    rw [hp]
    exact ht'

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
