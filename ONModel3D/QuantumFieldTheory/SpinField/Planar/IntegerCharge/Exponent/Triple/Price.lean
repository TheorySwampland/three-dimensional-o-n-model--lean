module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Price

/-! At equal radii the two-scale unit is exactly the local charge
amplitude. The ordinary part of the auxiliary estimate therefore
costs the ratio of this amplitude to the magnetic mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion (Slope)

variable {ν : State} {ρ : Slope} {K : ℝ} {i : ℕ}

private theorem Record.diagonal (h : Record ρ ν K i) (hν : IsFreeBoundaryState betaChi ν) :
    Fusion.GoodAt ρ ν K i i := by
  refine ⟨h.inner, h.inner, h.localCharge, ?_⟩
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left ((Long.Range.dyadicWeight_le_weight _ _ _).trans
    ((Long.Range.regular_iff_weight (by positivity)).mp h.localCharge)) (mass_pos hν i).le

private theorem unit_same (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) :
    Fusion.Estimate.unit ν (2^i) (2^i) = amp ν i :=
  mul_div_cancel_left₀ _ (mass_pos hν i).ne'

theorem Record.width (hν : IsFreeBoundaryState betaChi ν) (h : Record ρ ν K i) :
    NearLeg.width ν ρ.val i ≤ K * amp ν i := by
  rw [← unit_same hν]
  exact Fusion.Estimate.width_le_unit_at hν (h.diagonal hν)

theorem Record.floor (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K)
    (h : Record ρ ν K i) : Fusion.B ν 1 / K ≤ ((2:ℝ)^i)^ρ.val * amp ν i := by
  rw [← unit_same hν]
  exact Fusion.Estimate.unit_floor_at hν hK (h.diagonal hν)

theorem price (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) (hK : 1 ≤ K)
    (R : ℕ) (hR : 0 < R) :
    ∃ P : ℝ, 0 < P ∧ ∀ {i l k : ℕ}, Record ρ ν K i → 0 < l → k+2 ≤ i → l ≤ 8*R*2^k →
      let m := P * (((2:ℝ)^i)^ρ.val * amp ν i) * (l:ℝ)^(-ρ.val)
      NearLeg.width ν ρ.val k ≤ m ∧ NearLeg.width ν ρ.val (k+2) ≤ m ∧
      rate ν i * Threshold.axial ν (2^(k+2)) ≤ m := by
  obtain ⟨P,hP,hcost⟩ := Fusion.Estimate.Triple.price_at ρ hν K hK R hR
  refine ⟨P,hP,?_⟩
  intro i l k h hl hk hRk
  have he := hcost (h.diagonal hν) hl hk hRk
  rw [unit_same hν] at he
  refine ⟨he.1, he.2.1, ?_⟩
  rw [rate, div_mul_eq_mul_div, div_le_iff₀' (mass_pos hν i)]
  exact he.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
