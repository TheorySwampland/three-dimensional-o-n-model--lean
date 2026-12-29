module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Lift
import Mathlib.Tactic.Ring

/-! Exponentially accurate corner contours give the two lattice orders
required for crossing on a bounded rectangle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Filter

theorem interpolated {ι : Type*} {V : Filter ι} {R : ι → ℝ} {u B H C γ h : ℝ}
    {S : ι → ℤ → ℂ} (hR : Tendsto R V atTop) (hu : |u| < H) (hγ : 0 < γ)
    (hh : 0 < h) (hh' : h ≤ 1)
    (hS : ∀ᶠ i in V, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, |z.re| ≤ h → |z.im| ≤ H → ‖f z‖ ≤ B) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊h*R i⌋₊ →
        ‖f ((j:ℂ)/(R i:ℂ)) - S i j‖ ≤ C*Real.exp (-γ*R i)) :
    Crossing.Interpolated V R 1 u S := by
  classical
  let P (i : ι) (f : ℂ → ℂ) :=
    Differentiable ℂ f ∧
      (∀ z : ℂ, |z.re| ≤ h → |z.im| ≤ H → ‖f z‖ ≤ B) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊h*R i⌋₊ →
        ‖f ((j:ℂ)/(R i:ℂ)) - S i j‖ ≤ C*Real.exp (-γ*R i)
  let F (i : ι) : ℂ → ℂ := if hi : ∃ f, P i f then hi.choose else fun _ => 0
  have hF : ∀ᶠ i in V, P i (F i) := hS.mono fun i hi => by
    change ∃ f, P i f at hi
    simpa only [F,dite_eq_left hi] using hi.choose_spec
  have herror : ∀ᶠ i in V, C*Real.exp (-γ*R i) ≤ Real.exp (-(γ/2)*R i) := by
    have ht := Real.tendsto_exp_atTop.comp (hR.const_mul_atTop (half_pos hγ))
    filter_upwards [ht.eventually_ge_atTop C] with i hi
    calc
      _ ≤ Real.exp ((γ/2)*R i)*Real.exp (-γ*R i) :=
        mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsample : ∀ᶠ i in V, ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊h*R i⌋₊ →
      ‖F i ((j:ℂ)/(R i:ℂ)) - S i j‖ ≤ Real.exp (-(γ/2)*R i) := by
    filter_upwards [hF,herror] with i hi he j hj hjR
    exact (hi.2.2 j hj hjR).trans he
  refine ⟨h,H,F,hh,hh',hu,hF.mono (fun i hi => hi.1.differentiableOn),?_,?_,?_⟩
  · intro ε hε
    have ht := Real.tendsto_exp_atTop.comp (hR.const_mul_atTop hε)
    filter_upwards [hF,ht.eventually_ge_atTop B] with i hi hb z hz
    exact (hi.2.1 z (abs_le.mpr ⟨hz.1,hz.2.1⟩) hz.2.2).trans hb
  · refine ⟨γ/2,half_pos hγ,hsample.mono ?_⟩
    intro i hi j hj hjR
    have hs := hi (j:ℤ) (by omega) (by simpa only [Int.natAbs_natCast] using Nat.le_floor hjR)
    simpa only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv,
      Int.cast_natCast] using hs
  · refine ⟨γ/2,half_pos hγ,hsample.mono ?_⟩
    intro i hi j hj hjR
    have hs := hi (-(j:ℤ)) (by omega)
      (by simpa only [Int.natAbs_neg,Int.natAbs_natCast] using Nat.le_floor hjR)
    simpa only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv,
      Int.cast_neg,Int.cast_natCast,neg_mul] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
