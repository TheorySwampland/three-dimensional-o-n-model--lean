module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Cesaro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Parity

/-! Real and imaginary packets realize a complex Fejér average of a
translation pairing. The bound only uses absolute summability of the
translated correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Finset
open scoped ComplexConjugate

def realPart (p : ℝ) (m : ℕ) : ℝ := (wave m p).re
def imagPart (p : ℝ) (m : ℕ) : ℝ := (wave m p).im

def packetSum (m : ℕ) (c d : ℕ → ℝ) (f : ℤ → ℝ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m, c j * d i * f ((j:ℤ)-i)

private theorem wave_diff (p : ℝ) (i j : ℤ) :
    wave (j-i) p = wave j p * conj (wave i p) := by
  rw [sub_eq_add_neg, wave_add]
  congr 1
  rw [wave, wave, ← Complex.exp_conj]
  simp [Complex.conj_ofReal, Complex.conj_I]

theorem packet_eq (m : ℕ) (p : ℝ) (f : ℤ → ℝ) :
    (packetSum m (realPart p) (realPart p) f : ℂ) +
      packetSum m (imagPart p) (imagPart p) f +
      Complex.I * (packetSum m (imagPart p) (realPart p) f -
        packetSum m (realPart p) (imagPart p) f) =
      ∑ i ∈ range m, ∑ j ∈ range m, (f ((j:ℤ)-i) : ℂ) * wave ((j:ℤ)-i) p := by
  unfold packetSum
  push_cast
  simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [wave_diff]
  apply Complex.ext <;> simp [realPart, imagPart] <;> ring

theorem packet_le (m : ℕ) (p : ℝ) {f : ℤ → ℝ} (hf : Summable f) :
    packetSum m (realPart p) (realPart p) f + packetSum m (imagPart p) (imagPart p) f ≤
      m * ∑' j, |f j| := by
  have h : packetSum m (realPart p) (realPart p) f + packetSum m (imagPart p) (imagPart p) f =
      (∑ i ∈ range m, ∑ j ∈ range m, (f ((j:ℤ)-i) : ℂ) * wave ((j:ℤ)-i) p).re := by
    rw [← packet_eq]
    simp
  rw [h]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, |f ((j:ℤ)-i)| := by
      refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_wave, Complex.norm_real, Real.norm_eq_abs, mul_one, le_refl]
    _ ≤ ∑ _ ∈ range m, ∑' j, |f j| := by
      rw [rectangle (fun j => |f j|)]
      exact sum_le_sum fun _ _ => hf.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)
    _ = _ := by simp

theorem packet_tendsto (p : ℝ) {f : ℤ → ℝ} (hf : Summable f) :
    Filter.Tendsto (fun m : ℕ => (m:ℝ)⁻¹ •
      ((packetSum m (realPart p) (realPart p) f : ℂ) +
        packetSum m (imagPart p) (imagPart p) f +
        Complex.I * (packetSum m (imagPart p) (realPart p) f -
          packetSum m (realPart p) (imagPart p) f)))
      Filter.atTop (nhds (∑' j, (f j : ℂ) * wave j p)) := by
  have hs : Summable (fun j => (f j : ℂ) * wave j p) := by
    refine Summable.of_norm_bounded hf.norm fun j => ?_
    rw [norm_mul, norm_wave, Complex.norm_real, mul_one]
  refine (tendsto_average hs).congr fun m => ?_
  exact congrArg (fun z : ℂ => (m:ℝ)⁻¹ • z) (packet_eq m p f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
