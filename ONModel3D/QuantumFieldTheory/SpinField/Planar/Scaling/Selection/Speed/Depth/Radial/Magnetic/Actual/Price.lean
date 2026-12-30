module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Moment
import Mathlib.Tactic.Positivity

/-! A single visibility price suffices for every spatial polynomial.
This permits selection of pattern weights before either comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Filter Reference Meet
open scoped Topology

variable {A : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exponent varies with the level, independently of the moment order. -/
def price (_ n : ℕ) : ℝ := (1 + (n : ℝ)) ^ n

theorem price_weight (d : ℕ → ℕ) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ n, |Chain.Scale.Report.weight d k n| ≤ C * |price k n| := by
  let C := (1 + (d k : ℝ)) ^ (d k)
  have hC : 1 ≤ C := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine ⟨C,zero_le_one.trans hC,fun n => ?_⟩
  have hn : 1 ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [Chain.Scale.Report.weight,price,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  rcases le_total (d k) n with h | h
  · exact (pow_le_pow_right₀ hn h).trans (le_mul_of_one_le_left (by positivity) hC)
  exact (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr h) 1) _).trans
    (le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hn))

def Priced (c : Letter.Pattern A → ℝ) : Prop :=
  ∀ k, ∃ D ≥ (0 : ℝ), ∀ x, c x *
    (∑ n ∈ Finset.range (Cost.depth Reading.cubes x), |price k n| ^ k) ≤ D

theorem choose [Fintype A] (B : Reading.Tests A E) (P : Letter.Pattern A → ℝ) :
    ∃ c : Letter.Pattern A → ℝ, (∀ x, 0 < c x) ∧ (∀ x, c x ≤ 1) ∧
      (∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) ∧
      Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0) ∧
      (∀ x, c x * P x ≤ 1) ∧ Priced c :=
  Cost.choose B Reading.cubes price P

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Letter.Pattern A → ℝ} {B : Reading.Tests A E}
    {z p : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {l : Filter ℕ} {a : ℕ → ℝ} {d : ℕ → ℕ}

theorem Priced.control (h : Priced c) (hc : ∀ x, 0 < c x)
    (hr : Clipping.Reports l a (Reading.reports Reading.cubes Z₀ p)
      (Chain.Scale.Report.weight d)) :
    ObservedTable.Control l a Z₀ Reading.cubes p c :=
  Cost.control h hc hr (price_weight d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end
