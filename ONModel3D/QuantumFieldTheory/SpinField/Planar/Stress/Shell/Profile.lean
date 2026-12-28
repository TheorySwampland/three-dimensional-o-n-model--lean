module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Packet

/-!
# Monotonicity of the radial profile

Finite magnetic Gram positivity gives midpoint convexity on geometric
progressions. Convergence of a single split packet against a fixed
spectator pair bounds each such progression.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction

namespace Plane

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B s t u : ℝ} {A : Tensor}

theorem packet_cross (hc : G.IsConformal (fun _ => Δ)) (B : ℝ) (A : Tensor)
    (hu : 0 < u) (hu' : u ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    form G Δ (packet Δ B A hu hu') (packet Δ B A ht ht') = profile G Δ B A A (t * u) :=
  product_face hc hu (hu'.trans_lt (by norm_num)) ht (ht'.trans_lt (by norm_num)) A A B

theorem profile_midpoint (hc : G.IsConformal (fun _ => Δ)) (B : ℝ) (A : Tensor)
    (hu : 0 < u) (hu' : u ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    2 * profile G Δ B A A (t * u) ≤ profile G Δ B A A (u * u) + profile G Δ B A A (t * t) := by
  have he := form_sub hc (packet Δ B A hu hu') (packet Δ B A ht ht')
  rwa [packet_cross hc, packet_radial hc, packet_radial hc] at he

/-- Shrinking a face packet can only decrease its radial square. -/
theorem profile_le_of_limit (hc : G.IsConformal (fun _ => Δ))
    (hs : ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c))
    (hu : 0 < s) (hst : s ≤ t * t) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    profile G Δ B A A s ≤ profile G Δ B A A (t * t) := by
  rcases eq_or_lt_of_le hst with he | hl
  · exact le_of_eq (congrArg _ he)
  let r := s / (t * t)
  have hr : 0 < r := div_pos hu (mul_pos ht ht)
  have hr' : r < 1 := (div_lt_one (mul_pos ht ht)).mpr hl
  let f (n : ℕ) := profile G Δ B A A (t * t * r ^ n)
  have hv : Tendsto (fun n : ℕ => t * t * r ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      mul_pos (mul_pos ht ht) (pow_pos hr n)⟩
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul (t * t)
  obtain ⟨c, hc'⟩ := hs
  have hlim : Tendsto f atTop (𝓝 c) := hc'.comp hv
  have hd (n : ℕ) : 2 * f n ≤ f 0 + f (n + n) := by
    have hh : t * r ^ n ≤ 1 / 2 :=
      (mul_le_of_le_one_right ht.le (pow_le_one₀ hr.le hr'.le)).trans ht'
    have hp := profile_midpoint hc B A ht ht' (mul_pos ht (pow_pos hr n)) hh
    dsimp [f]
    rw [pow_zero, mul_one, pow_add, ← mul_mul_mul_comm t (r ^ n) t (r ^ n),
      show t * t * r ^ n = t * r ^ n * t by ring]
    exact hp
  have hh := first_le_initial hlim.bddAbove_range hd
  simpa only [f, pow_zero, pow_one, mul_one, r, mul_div_cancel₀ _ (mul_pos ht ht).ne'] using hh

theorem profile_le (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (ha : A.IsSymm) (hu : 0 < s) (hst : s ≤ t * t) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    profile G Δ B A A s ≤ profile G Δ B A A (t * t) :=
  profile_le_of_limit hc ⟨_, profile_tendsto hs ha A⟩ hu hst ht ht'

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
