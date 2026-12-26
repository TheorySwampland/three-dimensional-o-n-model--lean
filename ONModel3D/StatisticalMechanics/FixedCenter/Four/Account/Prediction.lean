module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Definition

/-! Uniform bounds on the pre-visit readings. The defect inequality
controls the center even when the linear prediction is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}
local notation "T" => DyadicTorus k

namespace Setup
variable (B : Setup N k R m)

variable (ω : Tape (DyadicTorus k) (R+1)) (i : Slot (DyadicTorus k) (R+1))

theorem observation (j : Fin (R+1)) : Stage.Observation B.hab B.H B.P j B.c :=
  ⟨B.cont, B.valid, Scan.bounds B.pos B.hab B.hca.symm B.hcb.symm B.window B.P j⟩

theorem x_eq (σ : Vertex T → Spin N) :
    B.x ω i σ = Stage.X B.hab B.H B.P (stage i) (B.P.site i) ω σ := by
  rw [Stage.X, Plan.atSite_site]
  rfl

theorem A_eq (σ : Vertex T → Spin N) :
    B.A ω i σ = Stage.A B.hab B.H B.P (stage i) (B.P.site i) ω σ := by
  rw [Stage.A, Plan.atSite_site]
  rfl

theorem factor (σ : Vertex T → Spin N) :
    Stage.Z B.hab B.H B.P (stage i) B.c (B.P.site i) ω σ ∈ Set.Icc (0:ℝ) 1 := by
  rw [Stage.Z, Plan.atSite_site]
  exact Compare.dyadic_look_factor B.hab B.pos.le B.window.plane B.window.hpos.le k
    (pre B.hab B.H B.P ω i σ) σ B.hca B.hcb (.inr (B.P.site i))

theorem ratio_sq (σ : Vertex T → Spin N) :
    (B.d ω i σ / B.x ω i σ)^2 ≤
      2 * Stage.Z B.hab B.H B.P (stage i) B.c (B.P.site i) ω σ := by
  by_cases hx : B.x ω i σ = 0
  · rw [hx, div_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg zero_le_two (B.factor ω i σ).1
  rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero hx), mul_right_comm, Stage.Z, Plan.atSite_site]
  exact Compare.dyadic_look_defect B.hab B.pos.le B.window.plane B.window.hpos.le k
    (pre B.hab B.H B.P ω i σ) σ B.hca B.hcb (.inr (B.P.site i))

theorem ratio_bound (σ : Vertex T → Spin N) : |B.d ω i σ / B.x ω i σ| ≤ 2 := by
  have h := B.ratio_sq ω i σ
  have h₁ := (B.factor ω i σ).2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem charge_le (z : B.Space) :
    B.test.charge ω i z ≤ Stage.penalty B.hab B.H B.P (stage i) (B.P.site i) ω (lift B.hab z) := by
  rw [Stage.penalty, Plan.atSite_site, ← B.x_eq, ← B.A_eq]
  change B.test.charge ω i z ≤ if z ∈ B.stop ω i then 1 + B.x ω i (lift B.hab z)^2 / B.A ω i (lift B.hab z) else 0
  simp only [test]
  split
  · rename_i hz
    rw [Set.indicator_of_mem hz]
    exact le_add_of_nonneg_left zero_le_one
  · rename_i hz
    rw [Set.indicator_of_notMem hz]

theorem charge_nonneg (z : B.Space) : 0 ≤ B.test.charge ω i z := by
  have h := ((B.observation (stage i)).point (B.P.site i) ω (lift B.hab z)).2.2.1
  have ha : 0 ≤ B.A ω i (lift B.hab z) := by
    rw [B.A_eq]
    exact (pow_nonneg ((B.observation (stage i)).point (B.P.site i) ω (lift B.hab z)).1 4).trans h
  by_cases hz : z ∈ B.stop ω i
  · simp only [test, Set.indicator_of_mem hz]
    exact div_nonneg (sq_nonneg _) ha
  · simp only [test, Set.indicator_of_notMem hz, le_refl]

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
