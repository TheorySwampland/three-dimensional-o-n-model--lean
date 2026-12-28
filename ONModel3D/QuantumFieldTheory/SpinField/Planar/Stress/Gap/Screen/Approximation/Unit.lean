module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Representation

/-! # Polynomial approximation of the prediction of a unit test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter
open Construction.Displacement.Report (Window SingleBox wall)

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m n r : ℕ}

open Displacement.Odd (bounded_pow)

theorem chain (ν : ProbabilityMeasure (SpinConfiguration 2)) {X Y Z : Observable}
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z) :
    (∫ σ, |X σ - Z σ|^2 ∂ν.toMeasure) ≤
      2 * (∫ σ, |X σ - Y σ|^2 ∂ν.toMeasure) +
      2 * (∫ σ, |Y σ - Z σ|^2 ∂ν.toMeasure) := by
  have ha := ((bounded_pow (hX.sub hY) 2).integrable ν).const_mul 2
  have hb := ((bounded_pow (hY.sub hZ) 2).integrable ν).const_mul 2
  simp only [Pi.sub_apply] at ha hb
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha hb]
  refine integral_mono ((bounded_pow (hX.sub hZ) 2).integrable ν) (ha.add hb) (fun σ => ?_)
  simp only [sq_abs]
  linarith only [sq_nonneg (X σ - 2 * Y σ + Z σ)]

theorem unit_fit (hν : IsFreeBoundaryState betaChi ν) (hs : SingleBox ν)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℕ, ∀ᶠ r : ℕ in atTop, ∀ X : Observable,
      Measurable X → DependsOn X (box (6*r) : Set Site) → (∀ σ, |X σ| ≤ 1) →
      ∃ P : Poly r, Fits ν d P ∧
        (∫ σ, |wall (12*r) X σ - P.eval σ|^2 ∂ν.toMeasure) ≤ δ^2 := by
  obtain ⟨m,C,noise,hC,hn,h⟩ := hs (δ/2) (half_pos hd)
  obtain ⟨d,hd'⟩ := (eventual_fit hν hC.le m hn (half_pos hd)).exists
  have hg : Tendsto (fun r : ℕ => 6*r) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 6)) tendsto_id
  refine ⟨d, ?_⟩
  filter_upwards [hg.eventually h, eventually_gt_atTop 0] with r hr hr' X hX hx hb
  obtain ⟨U,q,hq,hu⟩ := hr X hX hx hb
  rw [show 2*(6*r) = 12*r by omega] at hu
  obtain ⟨P,hP,hp⟩ := hd' r hr' U q hq
  have hw := U.value_test noise hq
  have hU : IsBoundedObservable (U.value noise q) := ⟨hw.1,1,hw.2⟩
  have hx' : IsBoundedObservable X := ⟨hX,1,hb⟩
  have hw' : IsBoundedObservable (wall (12*r) X) := hx'.gibbsAverage _
  refine ⟨P,hP,(chain ν hw' hU (bounded P)).trans ?_⟩
  linarith only [hu,hp]

def scale (M : ℝ) (P : Poly r) : Poly r :=
  {P with coeff := fun i => M * P.coeff i}

theorem eval_scale (M : ℝ) (P : Poly r) : (scale M P).eval = M • P.eval := by
  funext σ
  simp only [Poly.eval, scale, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rfl

theorem bound_scale (M : ℝ) {P : Poly r} (hp : Fits ν n P) :
    (scale M P).Bound ν n (1 + n + |M| * n) := by
  have h : (n:ℝ) ≤ 1 + n + |M| * n :=
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨hp.size, fun i => ?_, fun i => ⟨(hp.term i).degree, fun j x => ?_⟩⟩
  · change |M * P.coeff i| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hp.coeff i) (abs_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  · exact ((hp.term i).weight j x).trans
      (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _))

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
