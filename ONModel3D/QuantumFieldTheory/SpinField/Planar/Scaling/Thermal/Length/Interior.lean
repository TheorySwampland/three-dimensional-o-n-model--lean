module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Uniform

/-! The interior comparison in the thermal one-root argument.
At any prescribed enlargement the density estimates may be confined
to the original mass window. At sufficiently large enlargements an
alternative proof uses just the density at nine times the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Arrival Critical StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {D c : ℝ}

theorem Interior.intact {N t : ℕ} {z : Site} (hroom : ∀ x ∈ box t, z+x ∈ box N) :
    Linear.Clear (inside N z t) z t := by
  refine ⟨fun _ => ite_nonneg zero_le_one le_rfl,fun u => ?_,hroom,fun _ hu => ite_eq_left hu⟩
  simp only [inside,Pi.one_apply]
  split <;> simp

theorem Density.interior_at (hd : Density D c) (hc : 0 < c) {B : ℕ} (hB : 1 ≤ B) :
    ∃ d > (0 : ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi,
      ∀ i : ℕ, (2 : ℝ)^i * m β ≤ D → ∀ N z, (∀ x ∈ box (11*(B*2^i)), z+x ∈ box N) →
        Arrival.Interior (in_band hb).1.le d N i (B*2^i) z := by
  obtain ⟨d,hp,h⟩ := hd.clear hc B
  refine ⟨d,hp,fun β hb i hm N z hroom => ?_⟩
  exact h β hb (2^i) (B*2^i) (one_le_pow₀ one_le_two)
    (Nat.le_mul_of_pos_left _ hB) le_rfl (by simpa only [Nat.cast_pow,Nat.cast_two] using hm)
    N z _ (Interior.intact hroom)

/-- This is the interior field of `Linear.Input`. The hypothesis is
provided by `Wire.Input.density` in the enlarged mass window. -/
theorem Density.interior (hd : Density (9*D) c) (hc : 0 < c) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ d > (0 : ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi,
      ∀ i : ℕ, (2 : ℝ)^i * m β ≤ D → ∀ N z, (∀ x ∈ box (11*(B*2^i)), z+x ∈ box N) →
        Arrival.Interior (in_band hb).1.le d N i (B*2^i) z := by
  obtain ⟨B₀,hB₀,hdrop⟩ := Interior.enlargement
  refine ⟨B₀,fun B hB => ⟨Interior.fraction (9^3/c) (6*B) /
    (pointDecayConstant * (9^3/c)),?_,?_⟩⟩
  · exact div_pos (Interior.fraction_pos (by positivity) _) (mul_pos pointDecayConstant_pos
      (by positivity))
  intro β hb i hm N z hroom x hx y hy
  have hβ := in_band hb
  have hs : 1 ≤ 2^i := one_le_pow₀ one_le_two
  have hw : (↑(9*2^i : ℕ) : ℝ) * m β ≤ 9*D := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  exact Interior.clear hβ hs (Interior.intact hroom) hc (hd β hb _ (by omega) hw)
    (hB₀.trans hB) (hdrop B hB β hβ _ hs) hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
