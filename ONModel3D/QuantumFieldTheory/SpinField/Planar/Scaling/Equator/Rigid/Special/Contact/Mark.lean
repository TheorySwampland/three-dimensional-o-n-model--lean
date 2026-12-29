module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Interior

/-! The magnetic insertion attached to each puncture is the ordinary
Schwartz mark, with the same real spacing and normalization as the
transport term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Trace (Motion)
open Discrete (Raw)
open Ward.Detector (point)
open Observation.Lattice (term value value_eq)
open Speed (spacing)
open Peak.Wall (terminal)

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {n : ℕ}

theorem mark_term (ν : Mesh.Grid.Law) (q : Motion) (a : Spacing)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (j : Fin n) (x : Fin n → Site) :
    term ν a l (Function.update f j (q.mark (f j))) x =
      Estimate.weight ν a f x * (q.weight (point a (x j)) * spinMoment ν l x) := by
  rw [term_update,Estimate.weight,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [sampleCoeff,Trace.Motion.mark_apply]
  change _ * (q.weight (point a (x j)) * _) * _ * _ = _
  ring

theorem marked_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (q : Motion) (t : ℝ) (i : Separate.Test) :
    ConformalFieldTheory.Lattice.insert (boxLaw hν S t) i.l i.f (q.mark ∘ i.f) =
      ∑ x ∈ Tail.points ν (spacing t) i,
        Estimate.weight ν (spacing t) i.f x * marked ν q (spacing t) i.l x := by
  simp only [ConformalFieldTheory.Lattice.insert,← value_eq _ _ hν hS,
    value,Function.comp_apply,mark_term,marked,Finset.mul_sum]
  rw [Finset.sum_comm (s := Tail.points ν (spacing t) i)]
  refine Finset.sum_congr rfl fun k _ => tsum_eq_sum fun x hx => ?_
  rw [not_not.mp (mt Tail.mem_points.mpr hx),zero_mul]

theorem sum_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (i : Separate.Test) (q : Motion) {t : ℝ} (ht : 0 ≤ t) {H M r : ℕ} {U : Raw}
    {c E : ℝ} (hE : 0 ≤ E)
    (h : ∀ x ∈ Tail.points ν (spacing t) i,
      |(varianceUnit ν (Threshold.twoPoint_nonneg hν) (Response.mesh (terminal t))).val^i.n *
        (reading ν q (spacing t) U H M r i.l x + c * marked ν q (spacing t) i.l x)| ≤ E) :
    |weighted ν q (spacing t) U H M r i + c *
      ConformalFieldTheory.Lattice.insert (boxLaw hν S t) i.l i.f (q.mark ∘ i.f)| ≤
        (∏ j, Contact.size (i.f j)) * E := by
  have hz := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (Response.mesh (terminal t))).property
  rw [weighted,marked_eq hν hS,Finset.mul_sum,← Finset.sum_add_distrib]
  have hf := Discrete.Cover.Increment.total_le (pow_pos hz i.n) hE
    (Ward.Stream.word_mass hν ht i.f (Tail.points ν (spacing t) i))
    (f := fun x => c * marked ν q (spacing t) i.l x)
    (g := fun x => -reading ν q (spacing t) U H M r i.l x) (fun x hx => by
      rw [sub_eq_add_neg,← neg_add,mul_neg,abs_neg]
      exact h x hx)
  refine Eq.trans_le (congrArg abs (Finset.sum_congr rfl (fun x _ => ?_))) hf
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
