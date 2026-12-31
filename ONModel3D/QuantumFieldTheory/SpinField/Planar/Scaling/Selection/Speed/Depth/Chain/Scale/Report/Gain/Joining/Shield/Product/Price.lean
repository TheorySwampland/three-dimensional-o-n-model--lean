module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Free
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The loss from the number of ancestors is charged to the original
batch. Only its larger group pays the free-box rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Real (exp)
open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r₀ : ℕ}
    {H z a D χ : ℝ} {j k : ℕ}

/-- A uniform price after the local comparison at all sufficiently
large lattice radii. -/
def Price (ν : ProbabilityMeasure (SpinConfiguration 2)) (r₀ : ℕ) (H z : ℝ) : Prop :=
  ∀ {T Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Finset T} {g : T → Ω → ℝ},
    Nonempty (LocalProduct ν r₀ μ I g) →
      (∀ i ∈ I, (∫ x, g i x ∂μ) ≤ exp (-H)) →
        moment μ g I ≤ exp (-z) ^ I.card

theorem price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ r₀ : ℕ, ∃ γ c C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧
      ∀ H z : ℝ, 0 ≤ H → C + z ≤ c * H^γ → Price ν r₀ H z := by
  obtain ⟨r,γ,c,C,hγ,hγ',hc,hC,h⟩ := local_product hν
  refine ⟨r,γ,c,Real.log C,hγ,hγ',hc,?_⟩
  intro H z hH hz T Ω _ μ I g u hg
  obtain ⟨u⟩ := u
  refine (h hH u hg).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [← Real.exp_log hC,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem majority_cost (ha : 0 ≤ a) (hD : 0 ≤ D) (hχ : 0 ≤ χ)
    (hz : 2*(D + 2*a) ≤ z*χ) (hj : k ≤ 2*j)
    {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ exp (D*k) * y^χ)
    (h : y ≤ exp (-z)^j) :
    x ≤ exp (-a)^(2*k) := by
  refine hx.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy h hχ) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_natCast_mul,← Real.exp_mul,← Real.exp_add,← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have hk : (k:ℝ) ≤ 2*j := by exact_mod_cast hj
  have hm := mul_le_mul_of_nonneg_left hk (show 0 ≤ D + 2*a by positivity)
  push_cast
  linarith only [hm,mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
