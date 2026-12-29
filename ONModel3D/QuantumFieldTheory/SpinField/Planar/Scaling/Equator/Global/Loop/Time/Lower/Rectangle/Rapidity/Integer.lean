module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At integer displacements the cut symbol agrees with the layer
transfer up to the high-energy tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation

variable {ν : Grid.Law} {t j k : Fin 3} {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : ℝ}

theorem step_shift (L : Spectrum.Layer ν t H) (htk : t ≠ k) (v : Site) (n : ℤ) :
    L.step v * L.U (Spectrum.along k n) = L.step (v + Spectrum.along k n) := by
  have ht : (v + Spectrum.along k n) t = v t := by
    simp [Spectrum.along, Pi.add_apply, htk]
  simp only [Spectrum.Layer.step, ht, L.U_add, mul_assoc]

theorem integer {L : Spectrum.Layer ν t H} {D : Cone.Modes K 3 R} {π : Cone.Rep K H}
    (h : Spectrum.Cut L j k D π) (hR : 1 ≤ R) (htj : t ≠ j) (htk : t ≠ k)
    (x y : H) {m N : ℕ} (hm : m ≤ N) (hN : 0 < N) {v : Site}
    (hv : (N : ℤ) ≤ v t) (hk : v k = 0) :
    ‖entry D π x y m N ((v t : ℂ) / N) ((v j : ℂ) / N) -
        inner ℂ x (L.step (v - Spectrum.along t (m : ℤ)) y)‖ ≤
      ‖x‖ * ‖y‖ * Real.exp m * Real.exp (-(R ^ (-(1 / 4 : ℝ))) * (N : ℝ)) := by
  let u := v - Spectrum.along t (m : ℤ)
  have hut : u t = v t - (m : ℤ) := by simp only [u, Pi.sub_apply, Spectrum.along_time]
  have huj : u j = v j := by simp [u, Spectrum.along, Pi.sub_apply, htj.symm]
  have huk : u k = 0 := by simp [u, Spectrum.along, Pi.sub_apply, htk.symm, hk]
  have hu₀ : 0 ≤ u t := by
    rw [hut]
    exact sub_nonneg.mpr ((Int.ofNat_le.mpr hm).trans hv)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hgrid (n : ℤ) : (N : ℂ) * ((n : ℂ) / (N : ℂ)) = (n : ℂ) := by
    rw [mul_comm, div_mul_cancel₀ _ hNc]
  let T := D.transfer π 0 ((u t : ℂ) / R) ((u j : ℂ) / R) ((u k : ℂ) / R)
  have hent : entry D π x y m N ((v t : ℂ) / N) ((v j : ℂ) / N) = inner ℂ x (T y) := by
    simp only [entry, symbol, T, Cone.Modes.transfer, hgrid, hut, huj, huk,
      Int.cast_sub, Int.cast_natCast, Int.cast_zero, zero_div]
  let a := R ^ (-(1 / 4 : ℝ))
  have he : ‖T - L.step u‖ ≤ Real.exp (-(u t : ℝ) * a) := by
    rw [norm_sub_rev]
    exact h.error u hu₀
  have ha : 0 ≤ a := Real.rpow_nonneg (zero_le_one.trans hR) _
  have ha₁ : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hv' : (N : ℝ) ≤ (v t : ℝ) := by exact_mod_cast hv
  have hrate : Real.exp (-(u t : ℝ) * a) ≤ Real.exp m * Real.exp (-a * (N : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp, hut, Int.cast_sub, Int.cast_natCast]
    nlinarith only [mul_le_mul_of_nonneg_right hv' ha,
      mul_le_of_le_one_right (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) ha₁]
  rw [hent, ← inner_sub_right, ← sub_apply]
  calc
    _ ≤ (‖x‖ * ‖y‖) * Real.exp (-(u t : ℝ) * a) := operator_bound x y he
    _ ≤ (‖x‖ * ‖y‖) * (Real.exp m * Real.exp (-a * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hrate (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
