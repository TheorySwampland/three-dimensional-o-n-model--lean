module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Shift

/-! The scalar primitive of the balance includes a magnetic contact
and the boundary correction of the sensor. Away from their supports
it is exactly the shifted trace measured against the magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Stencil

open Critical Difference Source MeasureTheory
open Collision (State)
open StatisticalMechanics (shift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable (T : Stencil) (ν : State) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : Spacing) (w : Word) (c : ℝ) (R : ℕ) (x : Site)

def correction (y : Site) : ℝ :=
  force a w (Source.weight ν z a w S) T.sites c 1 y +
    (flux (trim T.sites (correlation ν S z a w T.toSensor)) 1 y -
      flux (correlation ν S z a w T.toSensor) 1 y)

def contact : ℝ := 3 * ∑ r ∈ Finset.range R, T.correction ν S z a w c (middle 1 r x)

def reading : ℝ :=
  ∫ σ, w.sample S z a σ * a.val ^ 3 * T.scalar ν R (shift x σ) ∂ν.toMeasure

variable {S}

theorem balance_eq (hS : IsRawField S) :
    Difference.scalar (balance ν S z a w T.toSensor c) 1 R x =
      T.reading ν S z a w R x + T.contact ν S z a w c R x := by
  rw [reading, ← mixed T ν R x z a w hS]
  simp only [Difference.scalar, primitive, contact, correction, balance, Pi.add_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

def Clear (y : Site) : Prop :=
  (∀ i, y + step i ∈ T.sites ∧ y - step i ∈ T.sites) ∧
  ∀ i, latticePoint a.val y ∉ tsupport ⇑(w.test i) ∧
    latticePoint a.val (y + step 1) ∉ tsupport ⇑(w.test i) ∧
    latticePoint a.val (y - step 1) ∉ tsupport ⇑(w.test i)

theorem correction_zero {y : Site} (h : T.Clear a w y) :
    T.correction ν S z a w c y = 0 := by
  have he (G : Tensor) : flux (trim T.sites G) 1 y = flux G 1 y := by
    unfold flux divergence
    exact Finset.sum_congr rfl fun i _ => by
      simp only [delta, trim, restrict, ite_eq_left (h.1 i).1, ite_eq_left (h.1 i).2]
  have hg (W : Fin w.n → Site → ℝ) : Source.gradient a w W 1 y = 0 := by
    exact Finset.sum_eq_zero fun i _ => by
      rw [fderiv_of_notMem_tsupport ℝ (h.2 i).1, zero_apply, mul_zero]
  have hd (W : Fin w.n → Site → ℝ) (u : Site)
      (hu : ∀ i, latticePoint a.val u ∉ tsupport ⇑(w.test i)) :
      density a w W u = 0 := by
    exact Finset.sum_eq_zero fun i _ => by
      rw [image_eq_zero_of_notMem_tsupport (hu i), mul_zero]
  rw [correction, he, sub_self, add_zero]
  simp [force, delta, restrict, hg, hd _ _ (fun i => (h.2 i).2.1),
    hd _ _ (fun i => (h.2 i).2.2)]

theorem scalar_of_clear (hS : IsRawField S)
    (h : ∀ r < R, T.Clear a w (middle 1 r x)) :
    Difference.scalar (balance ν S z a w T.toSensor c) 1 R x = T.reading ν S z a w R x := by
  rw [T.balance_eq ν z a w c R x hS, contact, Finset.sum_eq_zero, mul_zero, add_zero]
  exact fun r hr => T.correction_zero ν z a w c (h r (Finset.mem_range.mp hr))

theorem moment_eq (hS : IsRawField S) :
    Difference.moment T.sites (balance ν S z a w T.toSensor c) 1 R a w.move =
      ∑ y ∈ T.sites, w.move.weight (latticePoint a.val y) *
        (T.reading ν S z a w R y + T.contact ν S z a w c R y) := by
  simp only [Difference.moment, T.balance_eq ν z a w c R _ hS]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Stencil
end
