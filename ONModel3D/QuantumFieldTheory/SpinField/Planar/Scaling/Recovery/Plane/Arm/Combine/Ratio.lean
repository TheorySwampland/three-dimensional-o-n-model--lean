module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Combine

/-! A measurable table of cross products determines all ratios to the
same nonvanishing combination. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open Filter MeasureTheory
open scoped ComplexConjugate

variable {I Ω : Type*} [Fintype I] [ambient : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

theorem combine_ratio (g : I → Ω → ℂ) (hg : ∀ i, Measurable (g i))
    {m : MeasurableSpace Ω} (L : I → I → Ω → ℂ) (hL : ∀ i j, Measurable[m] (L i j))
    (hcross : ∀ i j, L i j =ᵐ[μ] fun x => conj (g i x) * g j x) :
    ∃ (c : I → ℂ) (r : I → Ω → ℂ),
      (∀ᵐ x ∂μ, combine c g x = 0 ↔ ∀ i, g i x = 0) ∧
      (∀ i, Measurable[m] (r i)) ∧
      (∀ i, r i =ᵐ[μ] fun x => conj (combine c g x) * g i x /
        (conj (combine c g x) * combine c g x)) ∧
      ∀ i, g i =ᵐ[μ] fun x => r i x * combine c g x := by
  obtain ⟨c,hc⟩ := @exists_combine I Ω _ ambient μ _ g hg
  let N (i : I) (x : Ω) := ∑ j, conj (c j) * L j i x
  let D (x : Ω) := ∑ j, c j * N j x
  let r (i : I) (x : Ω) := N i x / D x
  have hN (i : I) : Measurable[m] (N i) :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hL j i)
  have hD : Measurable[m] D :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hN j)
  have hr : ∀ i, r i =ᵐ[μ] fun x => conj (combine c g x) * g i x /
        (conj (combine c g x) * combine c g x) := by
    have hh : ∀ᵐ x ∂μ, ∀ i j, L i j x = conj (g i x) * g j x :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hcross i)
    intro i
    filter_upwards [hh] with x hx
    have hNx (j : I) : N j x = conj (combine c g x) * g j x := by
      simp only [N,hx,combine,map_sum,map_mul,Finset.sum_mul,mul_assoc]
    have hDx : D x = conj (combine c g x) * combine c g x := by
      calc
        _ = ∑ j, conj (combine c g x) * (c j * g j x) :=
          Finset.sum_congr rfl fun j _ => by rw [hNx,mul_left_comm]
        _ = _ := (Finset.mul_sum ..).symm
    change N i x / D x = _
    rw [hNx,hDx]
  refine ⟨c,r,hc,fun i => (hN i).div hD,hr,?_⟩
  intro i
  filter_upwards [hc,hr i] with x hx hri
  change r i x = _ at hri
  rw [hri]
  let z := combine c g x
  change g i x = (conj z * g i x / (conj z * z)) * z
  by_cases hz : z = 0
  · rw [hz,mul_zero]
    exact (hx.mp hz) i
  · have hconj : conj z ≠ 0 := by
      intro he
      apply hz
      apply Complex.conjLIE.injective
      rw [map_zero]
      exact he
    rw [mul_div_mul_left _ _ hconj,div_mul_cancel₀ _ hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
