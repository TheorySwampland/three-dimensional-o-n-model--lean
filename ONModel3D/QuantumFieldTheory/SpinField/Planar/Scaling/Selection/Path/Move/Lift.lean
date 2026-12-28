module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Reversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Origin
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Introduce an independent vertical variable for the table. A
translation by the difference of two actual tables is then an ordinary
time step on the product of the letter and table spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Lift

def pre (L : F →L[ℝ] X) (p : Family ι X E) : Family ι F E :=
  fun i => (p i).compContinuousLinearMap L

theorem pre_bound (L : F →L[ℝ] X) (hp : BoundedCoeff l p) :
    BoundedCoeff l (pre L p) := by
  intro n
  let K := ContinuousMultilinearMap.compContinuousLinearMapL (F := E) (fun _ : Fin n => L)
  exact (K.isBigO_comp _ l).trans (hp n)

theorem pre_jet (L : F →L[ℝ] X) (p : Family ι X E) (x : ι → F) (m : ℕ) (i : ι) :
    jet (pre L p) m x i = jet p m (fun j => L (x j)) i := by
  simp only [jet_eq_sum, term, pre, FormalMultilinearSeries.compContinuousLinearMap_apply]
  rfl

def base (q : Family ι X E) : Family ι (X × E) E :=
  pre (ContinuousLinearMap.fst ℝ X E) q +
    pre (ContinuousLinearMap.snd ℝ X E) (fun _ => FormalMultilinearSeries.id ℝ E 0)

def rise (p : Family ι X E) : Family ι (X × E) (X × E) :=
  fun i => (ContinuousLinearMap.inr ℝ X E).compFormalMultilinearSeries
    (pre (ContinuousLinearMap.fst ℝ X E) p i)

theorem base_bound (hq : BoundedCoeff l q) : BoundedCoeff l (base q) :=
  bounded_add (pre_bound _ hq) (pre_bound _ fun _ => isBigO_const_const _ one_ne_zero _)

theorem rise_bound (hp : BoundedCoeff l p) : BoundedCoeff l (rise p) :=
  bounded_linear _ (pre_bound _ hp)

theorem base_origin (q : Family ι X E) (i : ι) :
    origin (base q i) = origin (q i) := by
  change origin (q i) + 0 = _
  rw [add_zero]

theorem rise_origin (p : Family ι X E) (i : ι) :
    origin (rise p i) = (ContinuousLinearMap.inr ℝ X E) (origin (p i)) := rfl

theorem base_jet (q : Family ι X E) (z : ι → X × E) {m : ℕ} (hm : 1 ≤ m) (i : ι) :
    jet (base q) m z i = jet q m (fun j => (z j).1) i + (z i).2 := by
  rw [base, Secant.jet_add, pre_jet, pre_jet]
  exact congrArg (fun e => jet q m (fun j => (z j).1) i + e) (id_jet _ hm)

theorem rise_jet (p : Family ι X E) (z : ι → X × E) (m : ℕ) (i : ι) :
    jet (rise p) m z i = (0, jet p m (fun j => (z j).1) i) := by
  unfold rise
  rw [Secant.linear_jet, pre_jet]
  rfl

def sectionMap (A : Family ι (X × E) ((X × E) →L[ℝ] F)) : Family ι X (E →L[ℝ] F) :=
  fun i => ((ContinuousLinearMap.compL ℝ E (X × E) F).flip
    (ContinuousLinearMap.inr ℝ X E)).compFormalMultilinearSeries
      (pre (ContinuousLinearMap.inl ℝ X E) A i)

theorem section_bound {A : Family ι (X × E) ((X × E) →L[ℝ] F)}
    (hA : BoundedCoeff l A) : BoundedCoeff l (sectionMap A) :=
  bounded_linear _ (pre_bound _ hA)

theorem section_jet (A : Family ι (X × E) ((X × E) →L[ℝ] F))
    (z : ι → X) (m : ℕ) (i : ι) (v : E) :
    jet (sectionMap A) m z i v = jet A m (fun j => (z j,0)) i (0,v) := by
  unfold sectionMap
  rw [Secant.linear_jet, pre_jet]
  rfl

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
