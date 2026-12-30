module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time intervals needed by the two local
comparisons. The smaller scale power shortens the logarithmic
horizon and permits the stronger square-root input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open Filter MeasureTheory Reference Real
open Recovery.Letter (Word)
open Carrier.Tier (Route)
open Meet (PositiveScale)
open scoped Topology Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {b m a k M : ℕ}
    {r : Route A (Word A b)} {η κ α D c L σ B C d x J γ y v ε : ℝ} {e : A ≃ A}
    {p q : ℕ → ℤ → Letters A} {l : Filter ℕ} {w : ℕ → ℝ}

def chain (p : ℕ → ℤ → Letters A) (s : Test w L) (j : ℤ) :=
  fun i : ℕ => p s.1.1 (s.1.2.val + (j+i))

def Access (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : Route A (Word A b))
    (η κ α D : ℝ) (e : A ≃ A) (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ)
    (p q : ℕ → ℤ → Letters A) : Prop :=
  ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ C > (0:ℝ), ∀ L : ℝ,
    ∀ᶠ s in sample l w m L, ∀ j : ℤ, (j.natAbs:ℝ) ≤ C*(1-log s.2) →
      ∀ K : ℕ, (K:ℝ) ≤ C*(1-log s.2) →
      Available ν r η κ α D e K (chain p s j) (chain q s j) ((√s.2)^σ) c J

theorem small (hw : PositiveScale l w) (hσ : 0 < σ) (m : ℕ) (L : ℝ) :
    Tendsto (fun s : Test w L => (√s.2)^σ) (sample l w m L) (𝓝[>] 0) := by
  have hr := Gain.radius hw m L
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hr.pos.mono fun _ h =>
    rpow_pos_of_pos (sqrt_pos_of_pos h) _⟩
  simpa only [sqrt_zero,zero_rpow hσ.ne'] using hr.zero.sqrt.rpow_const (Or.inr hσ.le)

theorem span (hx : 0 < x) (hx' : x ≤ 1) (hσ : σ ∈ Set.Ioc (0:ℝ) 1) :
    √x ≤ (√x)^σ ∧ 1-log ((√x)^σ) ≤ 1-log x := by
  have hh : √x ≤ 1 := (sqrt_le_sqrt hx').trans_eq sqrt_one
  have ht : √x ≤ (√x)^σ := (rpow_one _).symm.trans_le
    (rpow_le_rpow_of_exponent_ge (sqrt_pos_of_pos hx) hh hσ.2)
  have hu : x ≤ √x :=
    (sq_sqrt hx.le).symm.trans_le (by rw [pow_two]; exact mul_le_of_le_one_right (sqrt_nonneg _) hh)
  exact ⟨ht,sub_le_sub_left (log_le_log hx (hu.trans ht)) _⟩

theorem shift_bound {j : ℤ} {i K : ℕ} (hi : i ≤ K)
    (hj : (j.natAbs:ℝ) ≤ B*(1-log x)) (hK : (K:ℝ) ≤ C*(1-log x)) :
    ((j+i).natAbs:ℝ) ≤ (B+C)*(1-log x) := by
  refine (Nat.cast_le.mpr (Int.natAbs_add_le j (i:ℤ))).trans ?_
  rw [Nat.cast_add,Int.natAbs_natCast,add_mul]
  exact add_le_add hj ((Nat.cast_le.mpr hi).trans hK)

theorem power (hx : 0 < x) : ((√x)^σ)^(exponent γ y/32) = x^(σ*exponent γ y/64) := by
  rw [sqrt_eq_rpow,← rpow_mul hx.le,← rpow_mul hx.le]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
