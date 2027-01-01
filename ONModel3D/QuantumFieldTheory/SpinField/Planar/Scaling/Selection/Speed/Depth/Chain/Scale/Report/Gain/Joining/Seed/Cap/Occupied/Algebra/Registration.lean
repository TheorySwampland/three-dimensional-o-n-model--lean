module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Activity

/-! Sum over the prescribed registration fibres. A forbidden product
has value zero before and after interpretation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum
open Spherical.Pressure.Fusion
open scoped Classical

variable {I X J σ R : Type} [CommRing R] [Algebra ℝ R] {z : σ → R}
    {G : Gas I} {S : Finset I} {H : Gas X} {T : Finset (Finset X)}
    (r : Registration G S H T J) {f : J → MvPolynomial σ ℂ} {g : J → R}

theorem fold {D : Finset J} (p : J → I)
    (h : ∀ j ∈ D, Interpret z (f j) (g j)) (i : I) :
    Interpret z (Translation.Vacuum.fold D p f i) (Translation.Vacuum.fold D p g i) :=
  sum fun j hj => h j (mem_filter.mp hj).1

theorem registered (h : ∀ j ∈ r.domain, Interpret z (f j) (g j)) (i : I) :
    Interpret z (r.original f i) (r.original g i) :=
  fold r.label h i

theorem compatible (A : Gas J) {t : Finset J}
    (h : ∀ j ∈ t, Interpret z (f j) (g j)) :
    Interpret z (compatibleProduct A f t) (compatibleProduct A g t) := by
  unfold compatibleProduct
  split
  · exact prod h
  exact zero _

theorem result (h : ∀ j ∈ r.domain, Interpret z (f j) (g j)) (i : Finset X) :
    Interpret z (r.result f i) (r.result g i) := by
  refine fold (fun t : Finset J => t.biUnion r.site) ?_ i
  intro t ht
  exact compatible _ fun j hj => h j (mem_powerset.mp (mem_filter.mp ht).1 hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
