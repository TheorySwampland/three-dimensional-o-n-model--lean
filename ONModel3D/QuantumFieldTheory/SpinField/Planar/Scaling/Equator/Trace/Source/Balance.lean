module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Work

/-! The two experimental errors are the work of one and the same
lattice vector. Everything in this vector is a finite-site expression
or a moment of the given spin state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source

open Critical Difference ConformalFieldTheory
open Collision (State)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable (ν : State) (S : LatticeFamily) (z : Spacing → Spacing) (a : Spacing)
    (w : Word) (T : Sensor) (c : ℝ)

/-- The cutoff includes the support of every sampled test derivative. -/
def Encloses : Prop :=
  ∀ i x, x ∉ T.sites → latticePoint a.val x ∉ tsupport ⇑(w.test i)

def balance : Fin 3 → Site → ℝ :=
  force a w (weight ν z a w S) T.sites c + flux (trim T.sites (correlation ν S z a w T))

private theorem pair_add (B : Finset Site) (F G v : Fin 3 → Site → ℝ) :
    pair B (F + G) v = pair B F v + pair B G v := by
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

variable {S}

theorem shear (hS : IsRawField S) (ht : Encloses a w T) :
    pair (thicken T.sites) (balance ν S z a w T c) (sampled a w.move.shear) =
      2 * a.val * w.drift (law ν S z a) (T.diagonal ν S z a w) := by
  have he : Lattice.insert (law ν S z a) w.label w.test (w.move.slide ∘ w.test) =
      ∑ x ∈ T.sites, ∑ i, weight ν z a w S i x *
        w.move.slide (w.test i) (latticePoint a.val x) := by
    refine insert ν z a w hS fun i x hx => ?_
    simp only [Function.comp_apply, Motion.slide_apply, fderiv_of_notMem_tsupport ℝ (ht i x hx),
      zero_apply, neg_zero]
  rw [balance, pair_add, force_shear, work_shear ν z a w T hS, Word.drift, he, mul_add]

theorem axial (hS : IsRawField S) (ht : Encloses a w T) :
    pair (thicken T.sites) (balance ν S z a w T c) (sampled a w.move.axial) =
      2 * a.val * w.remainder (law ν S z a) (T.diagonal ν S z a w) c := by
  have he : Lattice.insert (law ν S z a) w.label w.test (w.move.stretch ∘ w.test) =
      ∑ x ∈ T.sites, ∑ i, weight ν z a w S i x *
        w.move.stretch (w.test i) (latticePoint a.val x) := by
    refine insert ν z a w hS fun i x hx => ?_
    simp only [Function.comp_apply, Motion.stretch_apply, fderiv_of_notMem_tsupport ℝ (ht i x hx),
      zero_apply, image_eq_zero_of_notMem_tsupport (ht i x hx), mul_zero, neg_zero, sub_zero]
  have hc : w.contact (law ν S z a) =
      ∑ x ∈ T.sites, ∑ i, weight ν z a w S i x *
        w.move.mark (w.test i) (latticePoint a.val x) := by
    unfold Word.contact
    refine insert ν z a w hS fun i x hx => ?_
    simp only [Function.comp_apply, Motion.mark_apply,
      image_eq_zero_of_notMem_tsupport (ht i x hx), mul_zero]
  rw [balance, pair_add, force_axial, work_axial ν z a w T hS,
    Word.remainder, Word.scalar, he, hc]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source
end
