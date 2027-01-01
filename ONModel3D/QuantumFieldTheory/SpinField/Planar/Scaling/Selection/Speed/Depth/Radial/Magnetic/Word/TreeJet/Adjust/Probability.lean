module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Determine each table entry by evaluating the baseline on a single-atom indicator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical Reference Meet.Mixing
variable {A X : Type} [Fintype A] [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s : ℕ} {n : ℤ} {q : Letters A}

theorem probability (hb : Baseline U s n) (x : X)
    (he : ∀ S, Profile.base ∘ Profile.test U s n (S := S) = mean q S)
    (S : Finset Site) (z : ↥S → A) : (table hb S x).base z = entries q S z := by
  let f := fun y : ↥S → A => if y = z then (1:ℝ) else 0
  have h := (table_mass (x := x) hb f).trans (congrFun (he S) f)
  simpa only [f,Model.mass,mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
