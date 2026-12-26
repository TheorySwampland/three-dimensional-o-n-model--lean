module

public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Angle
public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Pair
import Mathlib.Tactic

/-! The overlap has a Gaussian limit for any convergent sequence of
rescaled chord lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open MeasureTheory Filter
open scoped Topology

variable {N : ℕ+} {ρ u : ℝ} {r : ℕ}
    {α : Type*} {l : Filter α} {L : α → ℕ+} {e f : α → Spin N}

theorem limit (hρ : 0 < ρ) (hr : 0 < r) (hL : Tendsto L l atTop)
    (hu : Tendsto (fun i => Real.sqrt (L i).val * ‖(e i).val - (f i).val‖) l (𝓝 u)) :
    Tendsto (fun i => overlap (kappa ρ r (L i)) (e i) (f i)) l (𝓝 (Real.exp (-ρ*u^2/(2*r)))) := by
  have hr' := ratio_two N (kappa_limit hρ hr hL) (norm_limit hL hu)
  have h := (defect_limit ρ r hL hu).rexp.mul hr'
  rw [mul_one] at h
  refine h.congr fun i => ?_
  rw [overlap_eq,mul_div_assoc]

theorem limit_integral (hρ : 0 < ρ) (hr : 0 < r) (hL : Tendsto L l atTop)
    (hu : Tendsto (fun i => Real.sqrt (L i).val * ‖(e i).val - (f i).val‖) l (𝓝 u)) :
    Tendsto (fun i => (∫ x, angular (kappa ρ r (L i)) (e i) x *
      angular (kappa ρ r (L i)) (f i) x ∂sphereLaw N) / b N (2 * kappa ρ r (L i))) l
      (𝓝 (Real.exp (-ρ*u^2/(2*r)))) := by
  refine (limit hρ hr hL hu).congr fun i => ?_
  rw [integral_mul,overlap_eq]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
