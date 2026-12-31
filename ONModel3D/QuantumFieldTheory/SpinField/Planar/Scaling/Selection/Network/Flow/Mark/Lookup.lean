module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Extract

/-! Sample the direct, source and edge entries, retaining the exact powers of the observation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Slot
open scoped Classical

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {x : (ι → ℝ) → Table.Map F.Tone}

variable (a : Atom ι F u) (h : Room F u η γ) (p : Placement F u)
    (o : F.Tables)

namespace Atom

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (t : Trace ι J) (hx : AnalyticAt ℝ x 0) (O : Family)
include hx

theorem base :
    (t.extract (a.loop h p o x O)).base = a.result t (t.diagram o η x) O 0 := by
  simp only [Trace.extract,loop_base]
  exact a.take_scalar t o η hx O 0

theorem direct (n : ℕ) :
    (t.extract (a.loop h p o x O)).direct n =
      (algebraMap ℝ J γ)^(n+1) * a.result t (t.diagram o η x) O (n+1) := by
  simp only [Trace.extract,loop_direct]
  rw [t.const_mul _ (a.scalar_analytic o η hx O (n+1)),map_pow,a.take_scalar t o η hx]

theorem source (n : ℕ) (i : κ) :
    (t.extract (a.loop h p o x O)).source n i =
      (algebraMap ℝ J γ)^(n+1) * ∑ j, algebraMap ℝ J (F.ends.left i j) *
        a.result t (t.diagram o η x) (F.topWord j Frame.unit.2) (n+1) := by
  let f (j) := a.scalar o η x (F.topWord j Frame.unit.2) (n+1)
  have hf (j) : AnalyticAt ℝ (f j) 0 := a.scalar_analytic o η hx _ _
  have hg : AnalyticAt ℝ (fun z => ∑ j, F.ends.left i j * f j z) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hf j)
  simp only [Trace.extract,loop_source]
  rw [t.const_mul _ hg,map_pow,t.weighted _ hf]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (a.take_scalar t o η hx _ _))

theorem edge (n : ℕ) (j : κ) :
    (t.extract (a.loop h p o x O)).edge n (Pi.single j 1) =
      (algebraMap ℝ J γ)^(n+1) * (template ι p j).result t (t.diagram o η x) O (n+1) := by
  simp only [Trace.extract,Trace.form_single,loop_edge]
  rw [t.const_mul _ ((template ι p j).scalar_analytic o η hx O (n+1)),map_pow,
    take_scalar _ t o η hx]

end Atom

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
