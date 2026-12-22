module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Action

/-! Delete the edges incident to the observation set in the
continuation kernel. Each remaining edge has both jump orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

def mask (g : Bridge.Graph I E) (S : Finset I) : Bridge.Graph I E where
  left := g.left
  right := g.right
  coupling e := if g.left e ∈ S ∨ g.right e ∈ S then 0 else g.coupling e
  nonneg _ := ite_nonneg le_rfl (g.nonneg _)

variable (g : Bridge.Graph I E) (S : Finset I)

omit [Fintype I] in
theorem jump_sum (i j : I) :
    g.jump i j = ∑ e, ((if g.left e = i ∧ g.right e = j then g.coupling e / 2 else 0) +
      if g.right e = i ∧ g.left e = j then g.coupling e / 2 else 0) := by
  rw [Graph.jump,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool,add_comm]; rfl

omit [Fintype I] in
theorem jump_symm (i j : I) : g.jump i j = g.jump j i := by
  rw [jump_sum,jump_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [add_comm]
  simp only [and_comm]

omit [Fintype I] in
theorem mask_jump (i j : I) :
    (mask g S).jump i j = if i ∈ S ∨ j ∈ S then 0 else g.jump i j := by
  have he (p : XY.Current.Arrow E) (hp : g.tail p = i ∧ g.head p = j) :
      (mask g S).coupling p.1 = if i ∈ S ∨ j ∈ S then 0 else g.coupling p.1 := by
    obtain ⟨rfl,rfl⟩ := hp
    rcases p with ⟨e,b⟩
    cases b <;> simp [Graph.tail,Graph.head,mask,or_comm]
  by_cases h : i ∈ S ∨ j ∈ S
  · rw [ite_eq_left h,Graph.jump]
    refine Finset.sum_eq_zero fun p _ => ?_
    split
    · next hp => rw [XY.Current.rate,he _ hp,ite_eq_left h,zero_div]
    rfl
  rw [ite_eq_right h,Graph.jump,Graph.jump]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : g.tail p = i ∧ g.head p = j
  · rw [ite_eq_left (show (mask g S).tail p = i ∧ (mask g S).head p = j from hp),
      ite_eq_left hp,XY.Current.rate,XY.Current.rate,he _ hp,ite_eq_right h]
  rw [ite_eq_right (show ¬ ((mask g S).tail p = i ∧ (mask g S).head p = j) from hp),
      ite_eq_right hp]

def quadratic (g : Bridge.Graph I E) (z : I → ℂ) : ℂ :=
  ∑ i, ∑ j, (g.jump i j:ℂ) * (z i * conj (z j))

theorem expand_quadratic (z : I → ℂ) :
    quadratic g z = ∑ e, (g.coupling e:ℂ) *
      ((z (g.left e) * conj (z (g.right e))).re : ℂ) := by
  simp only [quadratic,jump_sum,Complex.ofReal_sum,Complex.ofReal_add,add_mul,
    Finset.sum_mul,Finset.sum_add_distrib]
  simp only [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := E))]
  simp only [apply_ite,Complex.ofReal_zero,ite_mul,zero_mul,ite_and,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
