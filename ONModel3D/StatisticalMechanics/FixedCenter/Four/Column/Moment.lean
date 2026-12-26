module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Cumulant
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity

/-! The transverse fourth cumulant and longitudinal variance comparison
control the derivative of the transverse second moment in an arbitrary
real longitudinal field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang Moderate Moderate.Compare
open LayerBridge.Capacity (admit_field variance_nonneg)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang (approximation_of_admits)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g c : I → ℝ} {U H : (I → Spin N) → ℝ}

theorem admits_shift (h : Easy hab J g U) (u v : E → I) (c : I → ℝ) (s : ℝ) :
    Admits b (fun σ => Large.Plane.energy a u v J g U σ + s * projection c a σ) := by
  convert admit_field u v h.bond hab.symm g c 1 s h.allowed using 1
  funext σ
  simp only [Large.Plane.energy, LayerBridge.Capacity.field, one_mul]
  ring

theorem variance_le (h : Admits b H) (hab : a ≠ b) (hc : ∀ i, 0 ≤ c i) :
    |covariance H (projection c a) (projection c a)| ≤ spread (mean H) b c := by
  refine (h.abs_covariance_le hab.symm hc hc).trans ?_
  simp only [covariance, ← sq, spread]
  exact sub_le_self _ (sq_nonneg _)

theorem fourth_le (h : Admits b H) (hc : ∀ i, 0 ≤ c i) :
    covariance H (fun σ => projection c b σ ^ 2) (fun σ => projection c b σ ^ 2) ≤
      3 * spread (mean H) b c ^ 2 := by
  have hm := approximation_of_admits h hc
  have hu := hm.cumulant_four_nonpos
  rw [hm.cumulant_four] at hu
  simp only [covariance, ← sq, ← pow_mul, spread]
  exact (sub_le_self _ (sq_nonneg _)).trans (sub_nonpos.mp hu)

theorem cubic (h : Admits b H) (hab : a ≠ b) (hc : ∀ i, 0 ≤ c i) :
    covariance H (fun σ => projection c b σ ^ 2) (projection c a) ^ 2 ≤
      3 * spread (mean H) b c ^ 3 := by
  have hx := continuous_projection (N := N) c a
  refine (Large.Response.covariance_sq_le h.1 ((continuous_projection c b).pow 2) hx).trans ?_
  exact (mul_le_mul (fourth_le h hc) ((le_abs_self _).trans (variance_le h hab hc))
    (variance_nonneg h.1 hx) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
