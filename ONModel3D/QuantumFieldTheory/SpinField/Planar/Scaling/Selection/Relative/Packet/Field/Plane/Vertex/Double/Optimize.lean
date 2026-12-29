module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Interpolate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose the truncation level for a cubic quadratic cost and
a near-plane bounded cost. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {J : MeasurableSpace Ω}

theorem interpolation_height (hJ : J ≤ mΩ) (L : Lp ℝ 2 ρ →L[ℝ] ℝ)
    {A B t γ : ℝ} (hB : 0 ≤ B) (ht : 0 < t)
    (hbounded : ∀ X : Lp ℝ 2 ρ, AEStronglyMeasurable[J] X ρ →
      (∀ᵐ ω ∂ρ, |X ω| ≤ 1) → |L X| ≤ A*t^(-1+γ))
    (h₂ : ∀ X : Lp ℝ 2 ρ, AEStronglyMeasurable[J] X ρ → |L X| ≤ B*t^(-(3:ℝ)) * ‖X‖)
    {X : Lp ℝ 2 ρ} (hX : AEStronglyMeasurable[J] X ρ)
    {p : ℕ} (hp : 2 ≤ p) (hXp : MemLp X p ρ) :
    |L X| ≤ (A+B) * t^(-1+γ-2*(2+γ)/p) * lpNorm X p ρ := by
  let v := lpNorm X p ρ
  let α := 2*(2+γ)/(p:ℝ)
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  by_cases hv₀ : v = 0
  · have h0 := (lpNorm_eq_zero hXp (by exact_mod_cast (show p ≠ 0 by omega))).mp hv₀
    have he : X = 0 := Lp.ext (h0.trans (Lp.coeFn_zero _ _ _).symm)
    calc
      |L X| = 0 := by rw [he,map_zero,abs_zero]
      _ ≤ (A+B)*t^(-1+γ-α)*v := by rw [hv₀,mul_zero]
  have hv : 0 < v := lt_of_le_of_ne lpNorm_nonneg (fun he => hv₀ he.symm)
  let u := v*t^(-α)
  have hu : 0 < u := mul_pos hv (Real.rpow_pos_of_pos ht _)
  have he := interpolation_cut (mΩ := mΩ) hJ L (mul_nonneg hB (Real.rpow_nonneg ht.le _)) hu hbounded h₂ hX hp hXp
  have hsmall : A*t^(-1+γ)*u = A*t^(-1+γ-α)*v := by
    calc
      _ = A*(t^(-1+γ)*t^(-α))*v := by unfold u; ring
      _ = _ := by rw [← Real.rpow_add ht,sub_eq_add_neg]
  have hlarge : B*t^(-(3:ℝ))*(u^(1-(p:ℝ)/2)*v^((p:ℝ)/2)) = B*t^(-1+γ-α)*v := by
    rw [show u = v*t^(-α) from rfl,Real.mul_rpow hv.le (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le]
    calc
      _ = B*(t^(-(3:ℝ))*t^((-α)*(1-(p:ℝ)/2)))*(v^(1-(p:ℝ)/2)*v^((p:ℝ)/2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add ht,← Real.rpow_add hv,
          show 1-(p:ℝ)/2+(p:ℝ)/2 = 1 by ring,Real.rpow_one]
        congr 2
        unfold α
        field_simp [hp₀.ne']
        ring
  change |L X| ≤ (A+B)*t^(-1+γ-α)*v
  refine he.trans_eq ?_
  rw [hsmall,hlarge]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
