module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! Every compact magnetic lattice test is a finite combination of
unit-circle spins. Its nonnegative coefficients contain the cell volume
and the prescribed common unit at that very spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : State} {S : LatticeFamily} {p n : List RealTest} {a : RealTest}

namespace Removal

def sample (hS : IsRawField S) (z : UnitFn) (d : Spacing) (f : RealTest) : Test :=
  ⟨fun σ => magnetic ((z d).val • S d σ) f,
    (continuous_magnetic f).comp ((lattice_scaled hS z).continuous d)⟩

/-- At any spacing, all spin directions use the same finite sampling weights. -/
theorem sample_sum (hS : IsRawField S) (z : UnitFn) (d : Spacing)
    (f : RealTest) (s : Finset Site)
    (hs : ∀ x ∉ s, f (OrderedPhase.samplePoint (inverseMesh d) x) = 0) :
    sample hS z d f =
      ∑ x ∈ s, (d.val ^ 3 * (z d).val * f (OrderedPhase.samplePoint (inverseMesh d) x)) •
        spin x := by
  let w (x : Site) := d.val ^ 3 * (z d).val * f (OrderedPhase.samplePoint (inverseMesh d) x)
  apply ContinuousMap.ext
  intro σ
  have h := hasSum_magnetic hS z d σ f
  have hpoint (x : Site) : OrderedPhase.samplePoint (inverseMesh d) x = latticePoint d.val x :=
    samplePoint_inverseMesh d x
  simp only [← hpoint] at h
  rw [ContinuousMap.sum_apply]
  change magnetic ((z d).val • S d σ) f = ∑ x ∈ s, (w x • spin x) σ
  simp only [ContinuousMap.smul_apply, Complex.real_smul]
  refine h.unique (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
  rw [hs x hx, mul_zero, Complex.ofReal_zero, zero_mul]

theorem sample_positive (hS : IsRawField S) (z : UnitFn) (d : Spacing)
    (ha : Window a) : Positive (sample hS z d a) := by
  obtain ⟨R, hR⟩ := OrderedPhase.exists_sample_box (inverseMesh d) a ha.1
  rw [sample_sum hS z d a (box R) hR]
  exact positive_sum _ _ fun x =>
    mul_nonneg (mul_nonneg (pow_nonneg d.property.le _) (z d).property.le) (ha.2 _)

theorem sample_all (hS : IsRawField S) (z : UnitFn) (d : Spacing)
    (hp : Windows p) : All (p.map (sample hS z d)) := by
  intro u hu
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
  exact sample_positive hS z d (hp f hf)

theorem sample_value (ν : State) (hS : IsRawField S) (z : UnitFn) (d : Spacing)
    (p n : List RealTest) :
    value ν (p.map (sample hS z d)) (n.map (sample hS z d)) = moment (law ν S z d) p n := by
  rw [moment, law, ProbabilityMeasure.toMeasure_map, integral_map
    ((lattice_scaled hS z) d).1.aemeasurable (continuous_word p n).aestronglyMeasurable]
  simp only [value, List.map_map]
  rfl

end Removal

open Removal

theorem law_moment_sign (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (hp : Windows p) (hn : Windows n) :
    Sign (moment (law ν S z d) p n) (p.length ≠ n.length) := by
  simpa only [sample_value, List.length_map] using
    sign hν (sample_all hS z d hp) (sample_all hS z d hn)

theorem law_moment_real (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (hp : Windows p) (hn : Windows n) :
    moment (law ν S z d) p n = ((moment (law ν S z d) p n).re : ℂ) :=
  (law_moment_sign hν hS z d hp hn).1

theorem law_moment_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (hp : Windows p) (hn : Windows n) :
    0 ≤ (moment (law ν S z d) p n).re :=
  (law_moment_sign hν hS z d hp hn).2.1

theorem law_moment_unbalanced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (hp : Windows p) (hn : Windows n) (hne : p.length ≠ n.length) :
    moment (law ν S z d) p n = 0 :=
  (law_moment_sign hν hS z d hp hn).2.2 hne

theorem law_moment_remove (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (ha : Window a) (hp : Windows p) (hn : Windows n) :
    (moment (law ν S z d) (a :: p) n).re ≤
      ∑ j : Fin n.length, (moment (law ν S z d) [a] [n.get j]).re *
        (moment (law ν S z d) p (n.eraseIdx j.val)).re := by
  have h := bound hν (sample_positive hS z d ha) (sample_all hS z d hp) (sample_all hS z d hn)
  rw [Bound, ← List.map_cons, sample_value, mark_map] at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ => by
    dsimp only
    rw [sample_value, ← sample_value ν hS z d [a] [n.get i]]
    rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
