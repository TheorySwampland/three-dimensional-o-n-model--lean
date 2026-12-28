module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Cut

/-! # The two central insertions in a cut word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open NonGaussian
open scoped InnerProductSpace
open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

variable {ν : Grid.Law} {a j k : Fin 3} {L : Spectrum.Layer ν a H}
    {D : Modes K C R} {π : Rep K H} {A γ η : ℝ}

theorem magneticUnit_le (hν : IsFreeBoundaryState betaChi ν) (hR : 1 ≤ R) :
    magneticUnit ν R ≤ R ^ (3/2:ℝ) := by
  have hr := zero_lt_one.trans_le hR
  have hs : 1 ≤ boxSum ν (2 * ⌊R⌋₊) :=
    Critical.one_le_susceptibility (ν := ν) (Threshold.twoPoint_nonneg hν) _
  apply (sq_le_sq₀ (magneticUnit_nonneg ν hr.le) (by positivity)).mp
  rw [magneticUnit_sq hν hr, ← Real.rpow_mul_natCast hr.le, Nat.cast_two,
    show (3/2:ℝ)*2 = (3:ℕ) by norm_num, Real.rpow_natCast]
  exact div_le_self (by positivity) hs

private theorem sandwich {B : Type*} [NormedRing B]
    {Q F G U V W : B} {d : ℝ} (hd : 0 ≤ d) (hq : ‖Q‖ ≤ 1)
    (hf : ‖Q * F * Q‖ ≤ d) (hg : ‖Q * G * Q‖ ≤ d)
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hw : ‖W‖ ≤ 1) :
    ‖(Q * U * Q) * (F * ((Q * V * Q) * (G * (Q * W * Q))))‖ ≤ d^2 := by
  have h₁ := (norm_mul_le Q U).trans ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hu)
  have h₂ := (norm_mul_le W Q).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans hq)
  have h₃ := (norm_mul_le (Q*G*Q) (W*Q)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans hg)
  have h₄ := (norm_mul_le V (Q*G*Q*(W*Q))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans h₃)
  have h₅ := (norm_mul_le (Q*F*Q) _).trans (mul_le_mul hf h₄ (norm_nonneg _) hd)
  have h₆ := (norm_mul_le (Q*U) _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₅)
  simpa only [sq, mul_assoc] using h₆

theorem Magnetic.pair_le (hm : Magnetic ν A (D.heat π) L.M)
    (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hr : Range C R γ η z) (i j : Fin 2)
    {u v w r s q : ℂ} (h₁ : Gap γ η z t x y) (h₂ : Gap γ η z u v w)
    (h₃ : Gap γ η z r s q) :
    ‖D.transfer π z t x y * (((magneticUnit ν R : ℂ) • L.M i) *
      (D.transfer π z u v w * (((magneticUnit ν R : ℂ) • L.M j) *
        D.transfer π z r s q)))‖ ≤ leg A γ η z.im ^ 2 := by
  let m := reserve R γ η z.im
  rw [D.split π m z t x y, D.split π m z u v w, D.split π m z r s q]
  exact sandwich (hr.leg_nonneg hA.le) (D.norm_heat_le π m)
    (hm.normalized hν hr.hR hr.hγ hr.hγ' hr.hη hr.hη' hA.le hr.hh i)
    (hm.normalized hν hr.hR hr.hγ hr.hγ' hr.hη hr.hη' hA.le hr.hh j)
    (D.norm_block_le π hr.hC hr.hR h₁.space hr.hb h₁.last (hr.slope h₁))
    (D.norm_block_le π hr.hC hr.hR h₂.space hr.hb h₂.last (hr.slope h₂))
    (D.norm_block_le π hr.hC hr.hR h₃.space hr.hb h₃.last (hr.slope h₃))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
