module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Regular
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Spread
import Mathlib.Tactic

/-! Averaging a reading at fixed visible coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open FixedCenter.Large.Sign (average average_pos blind_average continuous_average Blind
  flip flip_hidden flip_other spread switch energy load)

variable [Fintype I] [DecidableEq I]

theorem blind_expectation (H F : (I → Spin N) → ℝ) :
    Blind 0 (expectation H F) := by
  intro ε σ
  rw [expectation, blind_average _ ε σ, blind_average _ ε σ]
  rfl

theorem continuous_expectation {H F : (I → Spin N) → ℝ} (hH : Continuous H)
    (hF : Continuous F) : Continuous (expectation H F) :=
  (continuous_average (hF.mul hH.rexp)).div (continuous_average hH.rexp)
    (fun _ => (average_pos (fun _ => Real.exp_pos _)).ne')

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {β h : ℝ} {p : Site →+ T}

def remainder (β : ℝ) (p : Site →+ T) (σ : T → Spin N) :=
  ∑ k ∈ Finset.univ.erase 0, energy (interaction β p) (fun i => (σ i).val k)

theorem blind_remainder : Blind (0 : Fin N) (remainder β p) := by
  intro ε σ
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [flip_other ε σ _ (Finset.mem_erase.mp hk).1]

omit [Fintype I] [DecidableEq I] in
theorem axis_flip (ε : I → ℤˣ) (σ : I → Spin N) :
    axis (flip 0 ε σ) = switch ε (axis σ) := by
  funext i
  simp [axis, switch, flip_hidden]

theorem average_axis (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (F : (T → ℝ) → ℝ) :
    average 0 (fun s => F (axis s) * Real.exp (action β p h s)) σ =
      spread (fun y => F y * Real.exp (energy (interaction β p) y + load (fun _ => h) y)) (axis σ) *
        Real.exp (remainder β p σ) := by
  have he (ε) : action β p h (flip 0 ε σ) =
      energy (interaction β p) (switch ε (axis σ)) + load (fun _ => h) (switch ε (axis σ)) +
        remainder β p σ := by
    rw [action_split, axis_flip]
    exact congrArg (_ + ·) (blind_remainder ε σ)
  rw [FixedCenter.Large.Sign.average, spread, mul_assoc, Finset.sum_mul]
  simp only [he, axis_flip, Real.exp_add, mul_assoc]

theorem average_exp (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :
    average 0 (fun s => Real.exp (action β p h s)) σ =
      mass (interaction β p) (fun _ => h) (axis σ) * Real.exp (remainder β p σ) := by
  simpa only [mass_eq, one_mul] using average_axis β p h σ (fun _ => 1)

theorem expectation_axis (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i : T) :
    expectation (action β p h) (fun s => axis s i) σ = field β p h σ i := by
  rw [expectation, average_exp, average_axis β p h σ (fun y => y i),
    mul_div_mul_right _ _ (Real.exp_pos _).ne', field, m, first_spread]

theorem expectation_pair (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i j : T) :
    expectation (action β p h) (fun s => axis s i * axis s j) σ =
      Wick.kernel (ghost (interaction β p) (fun _ => h)) (extend (axis σ)) (some i) (some j) := by
  rw [expectation, average_exp, average_axis β p h σ (fun y => y i * y j),
    mul_div_mul_right _ _ (Real.exp_pos _).ne', Wick.kernel, pair_spread]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
