module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Receiver

/-! Remove a positive double by summing over possible receivers. The bound on the walk kernel absorbs every contribution at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}
variable (h : Uniform ν x y V U B) (hp : Previous ν x y U B p) (hi : (p i).Heavy)
    (hij : i ≠ j)
local notation "S" => loaded p i
local notation "Q" => pads x y p i
local notation "W" => paths V Finset.univ
local notation "T" => term ν (word x y p) Q (x i)
local notation "M" => (cost U B p * corr ν Q)

include h hp hi

theorem heavy_row (j : ι) :
    legSum (receiver x y p i j) T ≤ 4 * W i j * M := by
  have h₀ := h.base.small.paths_nonneg Finset.univ i j
  have h₁ : 0 < corr ν Q := ((h.orient i).bound (loaded p i)).pos
  have h₂ := cost_pos h.base.ordinary h.base.charge p
  have h₃ : 0 ≤ W i j * M := mul_nonneg h₀ (mul_pos h₂ h₁).le
  have h₄ : 0 ≤ 4 * W i j * M := by linarith only [h₃]
  by_cases hij : i = j
  · rw [receiver,ite_eq_left hij,legSum_nil]
    exact h₄
  rw [receiver,ite_eq_right hij]
  by_cases hj : (p j).flip.Heavy
  · have hh := pay_center h hp hi hij hj
    have he : p j = .twoNeg ∨ p j = .twoNegTip := by
      revert hj
      cases p j <;> simp [Label.Heavy,Label.flip]
    rcases he with ht|ht
    · rw [ht,Label.target,legSum_cons,legSum_cons,legSum_nil,add_zero]
      linarith only [hh,pay_auxiliary h hp hi hij ht,h₃]
    rw [ht,Label.target,legSum_cons,legSum_nil,add_zero]
    linarith only [hh,h₃]
  have hn : j ∉ S := fun hmem => (mem_loaded.mp hmem).elim (Ne.symm hij) hj
  have ht : Label.target (x j) (y j) (p j) = Label.minus (x j) (y j) (p j) := by
    revert hj
    cases p j <;> simp [Label.Heavy,Label.flip,Label.target]
  rw [ht]
  have hm : ∀ q : Label, (Label.minus (x j) (y j) q).length ≤ 1 := by
    intro q
    cases q <;> simp [Label.minus]
  generalize he : Label.minus (x j) (y j) (p j) = l
  have hl := hm (p j)
  rw [he] at hl
  cases l with
  | nil => exact h₄
  | cons v vs =>
    have hv : vs = [] := by simpa using hl
    subst vs
    rw [legSum_cons,legSum_nil,add_zero]
    linarith only [pay_one h hp hi hij hn (v := v) (by rw [he]; simp),h₃]

theorem heavy : Bound ν x y U B p := by
  have hc : 0 < corr ν Q := ((h.orient i).bound S).pos
  apply le_of_mul_le_mul_right _ hc
  refine (heavy_exchange h.base.free hi).trans
    ((Finset.sum_le_sum fun j _ => heavy_row h hp hi j).trans ?_)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  apply mul_le_of_le_one_left (mul_pos (cost_pos h.base.ordinary h.base.charge p) hc).le
  linarith only [h.base.small.paths_sum Finset.univ i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
