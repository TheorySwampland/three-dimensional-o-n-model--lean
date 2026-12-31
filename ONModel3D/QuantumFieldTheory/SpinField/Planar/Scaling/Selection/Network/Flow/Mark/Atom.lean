module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template

/-! Finite linear combinations of local point masses, including a signed color average or a printed template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Slot
open scoped Classical

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {x : (ι → ℝ) → Table.Map F.Tone}

/-- The coefficients are analytic in the coordinate chart. The positions
and units of all legs and cuts are fixed. -/
structure Atom (ι : Type) [Fintype ι] (F : Frame κ) (u : ℝ) where
  n : ℕ
  label : Fin n → Local F u
  weight : Fin n → (ι → ℝ) → ℝ
  analytic : ∀ i, AnalyticAt ℝ (weight i) 0

/-- A chain of length zero does nothing. A positive length includes
one more radial step than there are intermediate marks. -/
def enter (F : Frame κ) : ℕ → Family → Family
  | 0 => id
  | n+1 => Slot.arm F n

namespace Atom

variable (a : Atom ι F u)

def input (η : Wide) (z : ι → ℝ) : Mass F u :=
  ∑ i, a.weight i z • point η (a.label i)

theorem input_analytic (η : Wide) : AnalyticAt ℝ (a.input η) 0 :=
  Finset.analyticAt_fun_sum _ fun i _ => (a.analytic i).smul analyticAt_const

def openState (t : Trace ι J) (V : Local F u → Space J) : Space J :=
  ∑ i, t.take (a.weight i) • V (a.label i)

def template (ι : Type) [Fintype ι] (p : Placement F u) (i : κ) : Atom ι F u where
  n := F.ends.count
  label j := ⟨F.lowWord j,p.localWord j⟩
  weight j _ := F.ends.right i j
  analytic _ := analyticAt_const

theorem template_input [Fintype κ] (p : Placement F u) (j : κ) (η : Wide) (z : ι → ℝ) :
    (template ι p j).input η z = p.column η (Pi.single j 1) :=
  (p.column_single η j).symm

def scalar (o : F.Tables) (η : Wide) (x : (ι → ℝ) → Table.Map F.Tone)
    (O : Family) (n : ℕ) (z : ι → ℝ) : ℝ :=
  ∑ i, a.weight i z * datum o η x (join O (enter F n (a.label i).val)) z

theorem scalar_analytic (o : F.Tables) (η : Wide) (hx : AnalyticAt ℝ x 0) (O : Family)
    (n : ℕ) : AnalyticAt ℝ (a.scalar o η x O n) 0 :=
  Finset.analyticAt_fun_sum _ fun i _ => (a.analytic i).mul (datum_analytic o η hx _)

def result (t : Trace ι J) (R : Family → J) (O : Family) (n : ℕ) : J :=
  ∑ i, t.take (a.weight i) * R (join O (enter F n (a.label i).val))

theorem take_scalar (t : Trace ι J) (o : F.Tables) (η : Wide)
    (hx : AnalyticAt ℝ x 0) (O : Family) (n : ℕ) :
    t.take (a.scalar o η x O n) = a.result t (t.diagram o η x) O n := by
  unfold scalar
  rw [t.sum (f := fun i z => a.weight i z * datum o η x
    (join O (enter F n (a.label i).val)) z)
    (fun i => (a.analytic i).mul (datum_analytic o η hx _))]
  exact Finset.sum_congr rfl fun i _ => t.mul (a.analytic i) (datum_analytic o η hx _)

end Atom

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
