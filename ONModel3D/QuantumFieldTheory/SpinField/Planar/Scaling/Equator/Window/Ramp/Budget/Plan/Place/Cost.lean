module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Height
import Mathlib.Tactic.Ring

/-! The two parts of the panel budget use the same unit interval and
the same grid. Only the price of the old record enters the deterministic
error term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Scale
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)

def Quarter (U W : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) (d : Rate) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1,
    (∫⁻ ω, ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) (D ∪ (t.panel W s).read)
      (truth (t.A U ω))) ∂(t.law U).toMeasure) ≤
        t.magnetic U μ X V P (D ∪ (t.panel W s).read) +
          ENNReal.ofReal (d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth P) D (truth W)) / 4)

variable {t} {μ : State} {X : ℝ} {U W V P : Finset Site} {D : Finset Label} {d : Rate}

theorem Quarter.average_le (h : t.Quarter U W μ X V P D d)
    (hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth W))
    (hm : (∫⁻ s in Set.Icc (0:ℝ) 1, t.magnetic U μ X V P (D ∪ (t.panel W s).read)) ≤
      ENNReal.ofReal (d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth P) D (truth W)) / 4)) :
    t.average U W (fun Y A => cmi (Shell.H μ X V) (truth P) (D ∪ Y.read) (truth A)) ≤
      ENNReal.ofReal (d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth P) D (truth W)) / 2) := by
  let z := d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth P) D (truth W))
  have hz : 0 ≤ z / 4 := by
    have hc := d.constant
    have hn := t.size.base
    unfold z
    positivity
  refine (setLIntegral_mono' measurableSet_Icc h).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one]
  refine (add_le_add hm le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_add hz hz, show z / 4 + z / 4 = z / 2 by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
