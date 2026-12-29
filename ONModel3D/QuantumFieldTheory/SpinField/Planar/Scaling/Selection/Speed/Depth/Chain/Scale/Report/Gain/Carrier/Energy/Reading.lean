module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Interpolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite word moments and the energy remainder in the actual spatial law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Letter.Packet.Field.Plane.Vertex (norm_pow_integral)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {W : Finset Site} {k : ℕ}

theorem word_moment (hp : ∀ S x, 0 < entries p S x) (W : Finset Site)
    (F : (↥W → A) → ℝ) (hk : 0 < k) :
    (table p hp W).mean (fun x => |F x| ^ k) =
      lpNorm ((Hilbert.tests p).expand W F) (k : ℝ≥0∞) p.toMeasure ^ k := by
  rw [norm_pow_integral (Lp.aestronglyMeasurable _) hk]
  refine (Meet.Bulk.cylinder p (fun x => |F x| ^ k)).symm.trans (integral_congr_ae ?_)
  filter_upwards [Meet.Terminal.evaluate_word p W F] with z hz
  rw [hz, Function.comp_apply, Real.norm_eq_abs]

theorem tail_moment (Y : Hilbert p) (F : (↥W → A) → ℝ) (hk : 0 < k)
    (hY : MemLp Y (↑(2 * k : ℕ)) p.toMeasure) :
    let X := (Hilbert.tests p).expand W F + Y
    Integrable (fun z => |X z - F (W.restrict z)| ^ k) p.toMeasure ∧
      (∫ z, |X z - F (W.restrict z)| ^ k ∂p.toMeasure) ≤
        lpNorm Y (↑(2 * k : ℕ)) p.toMeasure ^ k := by
  intro X
  have he : (fun z => |X z - F (W.restrict z)| ^ k) =ᵐ[p.toMeasure] fun z => |Y z| ^ k := by
    filter_upwards [Lp.coeFn_add ((Hilbert.tests p).expand W F) Y,
      Meet.Terminal.evaluate_word p W F] with z hz hf
    rw [show X z = (((Hilbert.tests p).expand W F : Hilbert p) z + Y z) from hz,
      hf, Function.comp_apply, add_sub_cancel_left]
  have hle : (k : ℝ≥0∞) ≤ (↑(2 * k : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (by omega)
  have hi : Integrable (fun z => |Y z| ^ k) p.toMeasure := by
    simpa only [Real.norm_eq_abs] using (hY.mono_exponent hle).integrable_norm_pow'
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  simp only [← Real.norm_eq_abs]
  rw [← norm_pow_integral (Lp.aestronglyMeasurable Y) hk]
  have hnorm : lpNorm Y (k : ℝ≥0∞) p.toMeasure ≤ lpNorm Y (↑(2 * k : ℕ)) p.toMeasure := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hY.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hle)
  exact pow_le_pow_left₀ (by rw [← toReal_eLpNorm]; exact ENNReal.toReal_nonneg) hnorm k

theorem energy_rate (k : ℕ) (hk : 0 < k) {C D d : ℝ} (hC : 0 < C) (hD : 0 < D) (hd : 0 < d) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℕ,
      (8 * D * (1 + (n : ℝ)) ^ 3) ^ (2 * k) ≤ M * (1 + (n : ℝ)) ^ (6 * k) ∧
      (C * D * Real.exp (-(d / 32 * (n : ℝ)))) ^ k ≤ M * Real.exp (-(c * (n : ℝ))) := by
  let M := (8 * D) ^ (2 * k) + (C * D) ^ k
  let c := (k : ℝ) * (d / 32)
  have hc : 0 < c := mul_pos (Nat.cast_pos.mpr hk) (by positivity)
  refine ⟨M, by dsimp [M]; positivity, c, hc, fun n => ⟨?_, ?_⟩⟩
  · rw [mul_pow, ← pow_mul, show 3 * (2 * k) = 6 * k by omega]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [mul_pow, ← Real.exp_natCast_mul, show (k : ℝ) * -(d / 32 * (n : ℝ)) = -(c * (n : ℝ)) by
    dsimp [c]; ring_nf]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
