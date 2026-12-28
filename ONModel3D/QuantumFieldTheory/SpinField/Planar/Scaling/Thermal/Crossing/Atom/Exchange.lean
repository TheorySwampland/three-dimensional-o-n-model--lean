module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom.Wick
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The exchanged equal-charge pattern degenerates to two same-sign
collisions at opposite centers. The prefactor left after dividing by
the threshold power has a finite limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom

open Critical Critical.Interaction Filter MeasureTheory Mobius Spectrum
open Collision (DoubleCollision)
open scoped Topology

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ} {μ : Spectrum}

private theorem continuous_point : Continuous point := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im
  · exact continuous_const

theorem reversed_zero (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    (hd : DoubleCollision σ) {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 1)) (hi : ∀ n, Interior (z n))
    (Δ : ℝ) : Tendsto (fun n => pattern (K 4) Δ reversed (z n)) atTop (𝓝 0) := by
  let q := fun n => point ∘ frame (z n)
  have hab : point (-1) ≠ point 1 := point_injective.ne (by norm_num)
  have ht := raw_zero hm hk hd hab (q := q)
    (fun n => point_injective.comp (hi n).frame_injective)
    ((continuous_point.tendsto _).comp hz.neg)
    ((continuous_point.tendsto _).comp hz) tendsto_const_nhds tendsto_const_nhds
  have hw := (hz.norm.const_mul (4:ℝ)).rpow_const (p := 2*Δ) (Or.inl (by norm_num))
  rw [← mul_zero ((4 * ‖(1:ℂ)‖) ^ (2 * Δ))]
  exact hw.mul ht

theorem exchange (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    value μ ((r : ℂ)^2) .charged / (r^2) ^ (2*Δ) =
      (4 / ‖1 - (r:ℂ)^2‖ ^ 2) ^ (2*Δ) *
        pattern (K 4) Δ reversed (target r ^ 2) := by
  have hf : Stress.ConformalFour (K 4) Δ := by
    intro l x hx
    refine ⟨?_, (hc 4 l x hx).2⟩
    simpa only [Nat.cast_ofNat] using (hc 4 l x hx).1
  have hi := interior_real hr hu
  have hs : pairedCharge ∘ swap = -reversed := by
    funext i
    fin_cases i <;> simp [pairedCharge, swap, Equiv.swap_apply_def, reversed]
  have he : ratio ((r:ℂ)^2) = (4 / ‖1 - (r:ℂ)^2‖ ^ 2) * r^2 := by
    rw [ratio, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    ring
  erw [← h.equal _ hi.square, pattern_swap hf (symmetric_of_moments hm hk) pairedCharge hi,
    hs, pattern_neg, he, Real.mul_rpow (by positivity) (sq_nonneg _)]
  have hp := (Real.rpow_pos_of_pos (sq_pos_of_pos hr) (2 * Δ)).ne'
  field_simp

theorem charged_zero (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ) (hd : DoubleCollision σ)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hu : ∀ n, r n < 1) (ht : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => value μ ((r n : ℂ)^2) .charged / (r n ^ 2) ^ (2*Δ)) atTop (𝓝 0) := by
  have hx : Tendsto (fun n => (r n : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using ht.ofReal
  have hz : Tendsto (fun n => target (r n) ^ 2) atTop (𝓝 1) := by
    have h₁ := tendsto_const_nhds (x := (1:ℂ)) (f := atTop (α := ℕ))
    simpa only [target, Pi.div_apply, sub_zero, add_zero, div_one, one_pow] using
      (((h₁.sub hx).div (h₁.add hx) (by norm_num)).pow 2)
  have hi (n : ℕ) : Interior (target (r n) ^ 2) :=
    ((interior_real (hr n) (hu n)).target_inside (by rw [Complex.ofReal_re]; exact hr n)).square
  have hv := reversed_zero hm hk hd hz hi Δ
  have ha := (((tendsto_const_nhds (x := (1:ℂ))).sub (hx.pow 2)).norm.pow 2)
  have hb := ((tendsto_const_nhds (x := (4:ℝ))).div ha (by norm_num)).rpow_const
    (p := 2*Δ) (Or.inl (by norm_num))
  have hh := hb.mul hv
  rw [mul_zero] at hh
  exact hh.congr fun n => (exchange h hm hk hc (hr n) (hu n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom
