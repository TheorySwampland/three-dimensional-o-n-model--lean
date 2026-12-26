module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! At zero vertical dose the two physical copies are independent.
The real-valued factorization uses conjugation symmetry of the same
free state on both sheets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian
open scoped ComplexConjugate

private theorem tagged_product (z : Reflect.Pair) (P : Legs) :
    (P.map (spin (angles z))).prod =
      ((tags true P).map (fun i => (XY.point (z.1 i) : ℂ))).prod *
      ((tags false P).map (fun i => (XY.point (z.2 i) : ℂ))).prod := by
  have ht : (fun i : Bool × Site => i.1 == true) = Prod.fst := by
    funext i
    cases i.1 <;> rfl
  have hf : (fun i : Bool × Site => i.1 == false) = (fun i => !i.1) := by
    funext i
    cases i.1 <;> rfl
  have he := ((List.filter_append_perm Prod.fst P).map (spin (angles z))).prod_eq
  rw [← he,List.map_append,List.prod_append]
  simp only [tags,ht,hf,List.map_map]
  refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left ?_))
    (congrArg List.prod (List.map_congr_left ?_))
  · rintro ⟨b,i⟩ hi
    have h : b = true := (List.mem_filter.mp hi).2
    subst b
    rfl
  · rintro ⟨b,i⟩ hi
    have h : (!b) = true := (List.mem_filter.mp hi).2
    cases b
    · rfl
    · contradiction

/-- Independence separates the complex words even without a symmetry
assumption on the common law. -/
theorem integral_product (ν : State) (P N : Legs) :
    (∫ z, product z P N ∂ν.toMeasure.prod ν.toMeasure) =
      siteMoment ν (tags true P) (tags true N) * siteMoment ν (tags false P) (tags false N) := by
  unfold siteMoment
  rw [← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [product,tagged_product,tagged_product,map_mul,mul_mul_mul_comm]

theorem physical_zero {ν : State} (hν : IsFreeBoundaryState betaChi ν) (P N : Legs) :
    physical ν 0 P N = (siteMoment ν (tags true P) (tags true N)).re *
      (siteMoment ν (tags false P) (tags false N)).re := by
  rw [physical_re]
  simp only [tilt_zero,Complex.ofReal_one,mul_one,integral_product]
  exact (congrArg Complex.re (congrArg₂ (· * ·)
    (siteMoment_real hν _ _) (siteMoment_real hν _ _))).trans
      (by rw [← Complex.ofReal_mul,Complex.ofReal_re])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
