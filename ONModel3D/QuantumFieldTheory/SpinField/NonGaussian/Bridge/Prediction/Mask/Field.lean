module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph

/-! Split a fixed boundary configuration from the free interior.
Keep the edges between two fixed vertices as a common factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

def field (g : Bridge.Graph I E) (S : Finset I) (v : I → ℂ) (i : I) :=
  if i ∈ S then 0 else ∑ j, (g.jump i j:ℂ) * v j

def off (S : Finset I) (z : I → ℂ) (i : I) := if i ∈ S then 0 else z i

def fixed (S : Finset I) (ξ : I → Spin 2) (i : I) :=
  if i ∈ S then (XY.point (ξ i):ℂ) else 0

def freeze (S : Finset I) (q : I → ℝ) (i : I) : ℝ := if i ∈ S then 1 else q i

variable (g : Bridge.Graph I E) (S : Finset I)

theorem quadratic_off (z : I → ℂ) :
    quadratic g (off S z) = quadratic (mask g S) z := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mask_jump]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [off,hi,hj]

theorem field_action (v z : I → ℂ) :
    quadratic g (off S z + v) =
      Clone.action (mask g S).jump (field g S v) z + quadratic g v := by
  have h₁ : (∑ i, conj (field g S v i) * z i) =
      ∑ i, ∑ j, (g.jump i j:ℂ) * (off S z i * conj (v j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [off,field,hi]
    simp only [off,field,ite_eq_right hi,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h₂ : (∑ i, field g S v i * conj (z i)) =
      ∑ i, ∑ j, (g.jump i j:ℂ) * (v i * conj (off S z j)) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [off,field,hi]
    simp only [off,field,ite_eq_right hi,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [jump_symm g j i,mul_assoc]
  rw [Clone.action,h₁,h₂]
  change _ = ((_ + _) + quadratic (mask g S) z) + _
  rw [← quadratic_off]
  simp only [quadratic,Pi.add_apply,map_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def spin (q : I → ℝ) (η : I → Spin 2) := Clone.amplitude q (XY.points I η)

omit [Fintype I] in
theorem freeze_spin (q : I → ℝ) (η ξ : I → Spin 2) :
    spin (freeze S q) (splice S η ξ) = off S (spin q η) + fixed S ξ := by
  funext i
  change (↑(Real.sqrt (freeze S q i)):ℂ)* (XY.point (splice S η ξ i):ℂ) = _
  by_cases hi : i ∈ S
  · simp [freeze,off,fixed,splice,hi]
  simp [freeze,off,fixed,splice,hi]; rfl

theorem exponential (q : I → ℝ) (η : I → Spin 2) :
    Complex.exp (quadratic g (spin q η)) = (density g q η:ℂ) := by
  rw [expand_quadratic,density,Complex.ofReal_exp,Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  let x := g.left e
  let y := g.right e
  change (g.coupling e:ℂ) * (↑((↑(Real.sqrt (q x)) * (XY.point (η x):ℂ)) *
    conj (↑(Real.sqrt (q y)) * (XY.point (η y):ℂ))).re:ℂ) = _
  rw [Graph.weaken,XY.inner_eq,XY.re,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.ofReal_mul,x,y]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
