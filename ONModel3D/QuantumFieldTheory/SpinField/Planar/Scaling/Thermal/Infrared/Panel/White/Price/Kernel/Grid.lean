module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Kernel.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Fresh.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Pilot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The nearest-center price for the actual fresh radii and selected microcells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Geometry Equator.Window.Ramp.Budget.Plan.Scale
open scoped BigOperators
variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {U : Finset Site} {i : ℕ} {S : Finset (Site × ℕ)} {p : Site × ℕ}

theorem fresh_price (ω : t.Ω U) (hi₀ : 0 < i) (hi : i < t.f) (hp : p ∈ S)
    (hp' : p.2 < i) (hpos : 1 ≤ t.freshRadius i S p)
    (hselected : ∀ q ∈ S, ∃ b ∈ t.selected ω, location t.r ω b = q.1) (K : ℝ) :
    let ρ := 3/2-2*t.α
    (t.θ * (K * leg ν (t.freshRadius i S p) / leg ν (t.length p.2)))^2 ≤
      (t.θ*K)^2 * t.C^4 * (2:ℝ)^ρ * (32:ℝ)^ρ *
      N^(Q ν t.r N (t.height p.2) - Q ν t.r N (t.height i) + 4*t.σ) *
        (1 + ∑ q ∈ S.erase p, Price.kernel (N^(t.height (i+1))) ρ (cell t.r p.1) (cell t.r q.1)) := by
  have hσ : 0 ≤ t.σ := t.resolution.reserve.le
  have hwidth : t.σ ≤ Equator.Window.Ramp.Budget.Plan.Scale.step t.J := by
    unfold σ
    linarith only [t.resolution.reserve, t.resolution.narrow]
  have hu : t.height p.2 + t.σ ≤ 1 :=
    (add_le_add_right hwidth _).trans (t.finish (hp'.trans hi))
  have hx : t.height i ≤ 1 :=
    (le_add_of_nonneg_right t.resolution.width.le).trans (t.finish hi)
  have ht : t.freshRadius i S p ≤ radius t.r N (t.height i) :=
    t.freshRadius_le_boundary.trans (radius_mono _ t.size.one (sub_le_self _ hσ))
  have hgeo := t.freshRadius_selected_index_ratio ω hi₀
    (t.height_mono (Nat.le_succ i)) hpos hp hselected
  have hNσ : 1 ≤ N^t.σ := Real.one_le_rpow t.size.one hσ
  have h := Price.squared_price t.resolution.growth (S.erase p) (fun q => cell t.r q.1) p
    t.resolution.inner t.resolution.large t.resolution.cap (t.height_nonneg p.2) hσ hu hx hpos ht hσ
    (Real.rpow_nonneg t.size.base.le (t.height (i+1))) (by norm_num : (0:ℝ) ≤ 32)
    (θ := t.θ) (K := K) (by
      rcases hgeo with he | ⟨q,hq,he⟩
      · exact .inl (he.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
      · right
        refine ⟨q,hq,he.trans ?_⟩
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hNσ)
            (Real.rpow_nonneg t.size.base.le _)) (by positivity))
  simp only at h
  rw [show Q ν t.r N (t.height p.2) - Q ν t.r N (t.height i) + 2*t.σ + 2*t.σ =
    Q ν t.r N (t.height p.2) - Q ν t.r N (t.height i) + 4*t.σ by ring] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
