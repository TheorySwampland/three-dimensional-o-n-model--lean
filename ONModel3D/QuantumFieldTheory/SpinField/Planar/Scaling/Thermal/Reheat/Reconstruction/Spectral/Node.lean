module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Region
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Envelope

/-! Add two real radii sequences to the countable planar probes.
They allow every sampled mode to be estimated at both ends of the
energy axis by other sampled modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Filter Crossing.Mobius
open Crossing (Sector partialWave_real interior_real)
open Crossing.Spectrum (partialWave)
open scoped Topology

abbrev Node := ↥probes ⊕ (Bool × ℕ)

theorem countable_nodes : Countable Node := by
  let := probes_countable.to_subtype
  infer_instance

def small (n : ℕ) : ℝ := (1 / 2 : ℝ)^n / 2

def large (n : ℕ) : ℝ := 1 - small n

theorem small_pos (n : ℕ) : 0 < small n := by unfold small; positivity

theorem small_lt (n : ℕ) : small n < 1 := by
  have h : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold small
  linarith

theorem large_pos (n : ℕ) : 0 < large n := sub_pos.mpr (small_lt n)

theorem large_lt (n : ℕ) : large n < 1 := sub_lt_self _ (small_pos n)

theorem small_zero : Tendsto small atTop (𝓝 0) := by
  simpa only [zero_div] using!
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).div_const (2:ℝ)

theorem large_one : Tendsto large atTop (𝓝 1) := by
  simpa only [sub_zero] using! small_zero.const_sub 1

def pointAt : Node → ℂ
  | .inl w => w.val
  | .inr (false,n) => small n
  | .inr (true,n) => large n

theorem node_interior (i : Node) : Interior (pointAt i) := by
  rcases i with w | ⟨b,n⟩
  · exact probes_interior w.property
  cases b
  · exact interior_real (small_pos _) (small_lt _)
  · exact interior_real (large_pos _) (large_lt _)

variable {g : Sector} {e : ℝ}

def mode (i : Node) (x : region g e) : ℝ := partialWave (pointAt i) x.val

theorem mode_continuous (i : Node) : Continuous (mode (g := g) (e := e) i) :=
  (continuous_wave (node_interior i).1).comp continuous_subtypeVal

theorem mode_small (n : ℕ) (x : region g e) :
    mode (.inr (false,n)) x = small n ^ x.val.1 :=
  partialWave_real (small_pos n) _

theorem mode_large (n : ℕ) (x : region g e) :
    mode (.inr (true,n)) x = large n ^ x.val.1 :=
  partialWave_real (large_pos n) _

theorem mode_majorant {i : Node} {a b : ℕ} (ha : small a < ‖pointAt i‖)
    (hb : ‖pointAt i‖ < large b) (x : region g e) :
    ‖mode i x‖ ≤ mode (.inr (false,a)) x + mode (.inr (true,b)) x := by
  rw [mode_small,mode_large]
  exact majorant (small_pos a) ha.le hb.le x.val

theorem positive_small (n : ℕ) (x : region g e) : 0 < mode (.inr (false,n)) x := by
  rw [mode_small]
  exact Real.rpow_pos_of_pos (small_pos n) _

theorem positive_large (n : ℕ) (x : region g e) : 0 < mode (.inr (true,n)) x := by
  rw [mode_large]
  exact Real.rpow_pos_of_pos (large_pos n) _

theorem mode_le (i : Node) (x : region g e) :
    |mode i x| ≤ ‖pointAt i‖ ^ x.val.1 := by
  rw [mode,partialWave,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Crossing.angular_cos]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
    (Crossing.abs_angular_le _ _ fun _ _ _ => Real.abs_cos_le_one _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
