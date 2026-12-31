module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Panel

/-! Sample a finite observation record entry by entry. This recovers both the ordinary real record and the quotient record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period Slot
open scoped Classical

namespace Trace

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [CommRing J] [Algebra ℝ J] (t : Trace ι J)
local notation "Z" => (ι → ℝ)
local notation "V" => (κ → ℝ)

def form (L : Z → V →L[ℝ] ℝ) : (κ → J) →ₗ[J] J :=
  Grid.dot fun j => t.take fun z => L z (Pi.single j 1)

def matrix (A : Z → V →L[ℝ] V) : Module.End J (κ → J) :=
  LinearMap.pi fun i => t.form fun z => (ContinuousLinearMap.proj i).comp (A z)

theorem form_single (L : Z → V →L[ℝ] ℝ) (j : κ) :
    t.form L (Pi.single j 1) = t.take (fun z => L z (Pi.single j 1)) := by
  change (∑ i, t.take (fun z => L z (Pi.single i 1)) * (Pi.single j 1 : κ → J) i) = _
  simp [Pi.single_apply]

theorem matrix_single (A : Z → V →L[ℝ] V) (i j : κ) :
    t.matrix A (Pi.single j 1) i = t.take (fun z => A z (Pi.single j 1) i) :=
  t.form_single (fun z => (ContinuousLinearMap.proj i).comp (A z)) j

def extract (l : Loop ι κ) : Record κ J where
  gram := t.matrix l.gram
  step n := t.matrix (l.step n)
  source n i := t.take fun z => l.source z (n+1 : ℕ) i
  base := t.take fun z => l.direct z 0
  direct n := t.take fun z => l.direct z (n+1 : ℕ)
  edge n := t.form (l.edge n)

theorem jet_extract [DecidableEq ι] (D : ι → MvPowerSeries ι ℝ) (M : ℕ) (l : Loop ι κ) :
    (jet D M).extract l = sampleRecord D M l := rfl

theorem base_extract (l : Loop Empty κ) : base.extract l = realRecord l := by
  refine Record.ext (vector_ext fun j => funext fun i => ?_)
    (funext fun n => vector_ext fun j => funext fun i => ?_) rfl rfl rfl
    (funext fun n => vector_ext fun j => ?_)
  · exact base.matrix_single l.gram i j
  · exact base.matrix_single (l.step n) i j
  exact base.form_single (l.edge n) j

end Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
