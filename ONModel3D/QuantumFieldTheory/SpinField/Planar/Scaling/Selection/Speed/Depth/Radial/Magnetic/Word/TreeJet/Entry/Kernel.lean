module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A family of independent private observations over the same finite
sample. Products of readings are read from this one kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

variable {Ω ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)]

def Kernel.independent (P : ∀ i, Kernel Ω (I i)) : Kernel Ω (∀ i, I i) where
  prob x y := ∏ i, (P i).prob x (y i)
  nonneg x y := prod_nonneg fun i _ => (P i).nonneg x (y i)
  total x := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => (P i).total x

theorem report_independent (P : ∀ i, Kernel Ω (I i)) (f : ∀ i, I i → Direction) :
    (∏ i, report (P i) (f i)) = report (Kernel.independent P) (fun y => ∏ i, f i (y i)) := by
  funext x
  simp only [Finset.prod_apply,report,Kernel.independent,map_prod,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
