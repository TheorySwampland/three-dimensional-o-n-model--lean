module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Lift

/-! Uniformly bounded row interpolants give the two ordered crossing samples. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial

open Filter

theorem interpolated {ι : Type*} {V : Filter ι} {R : ι → ℝ} {d u B : ℝ} {S : ι → ℤ → ℂ}
    (hR : Tendsto R V atTop) (hd : 0 < d) (hd1 : d ≤ 1) (hu : |u| < d)
    (h : ∀ᶠ i in V, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z ∈ Crossing.box (-d) d d, ‖f z‖ ≤ B) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊d * R i⌋₊ →
        ‖f (((j : ℝ) * (R i)⁻¹ : ℝ) : ℂ) - S i j‖ ≤ Real.exp (-R i)) :
    Crossing.Interpolated V R 1 u S := by
  classical
  let P (i : ι) (f : ℂ → ℂ) :=
    Differentiable ℂ f ∧ (∀ z ∈ Crossing.box (-d) d d, ‖f z‖ ≤ B) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊d * R i⌋₊ →
        ‖f (((j : ℝ) * (R i)⁻¹ : ℝ) : ℂ) - S i j‖ ≤ Real.exp (-R i)
  let F (i : ι) : ℂ → ℂ := if hi : ∃ f, P i f then hi.choose else fun _ => 0
  have hF : ∀ᶠ i in V, P i (F i) := h.mono fun i hi => by
    change ∃ f, P i f at hi
    simpa only [F, dite_eq_left hi] using hi.choose_spec
  refine ⟨d, d, F, hd, hd1, hu, hF.mono (fun i hi => hi.1.differentiableOn), ?_, ?_, ?_⟩
  · intro ε hε
    have hlarge := Real.tendsto_exp_atTop.comp (hR.const_mul_atTop hε)
    filter_upwards [hF, hlarge.eventually_ge_atTop B] with i hi hb z hz
    exact (hi.2.1 z hz).trans hb
  · refine ⟨1, one_pos, hF.mono ?_⟩
    intro i hi j hj hjd
    have hj0 : (j : ℤ) ≠ 0 := by omega
    have hf := hi.2.2 (j : ℤ) hj0 (by simpa only [Int.natAbs_natCast] using Nat.le_floor hjd)
    simpa only [Int.cast_natCast, neg_mul, one_mul] using hf
  · refine ⟨1, one_pos, hF.mono ?_⟩
    intro i hi j hj hjd
    have hj0 : -(j : ℤ) ≠ 0 := by omega
    have hf := hi.2.2 (-(j : ℤ)) hj0
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Nat.le_floor hjd)
    simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, Complex.ofReal_neg, one_mul] using hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial
end
