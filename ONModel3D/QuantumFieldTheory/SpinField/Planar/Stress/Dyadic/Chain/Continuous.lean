module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Definition
public import Mathlib.Topology.Instances.Matrix

/-! # Continuous dependence on the sensor locations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

section
variable {α : Type} [TopologicalSpace α] {u v : α → Point 2}

private theorem cont_cross (hu : Continuous u) (hv : Continuous v) :
    Continuous fun a => u a ⨯₃ v a := by
  apply continuous_pi
  intro i
  simp only [cross_apply]
  fin_cases i <;> dsimp <;> fun_prop

private theorem cont_action (A : Tensor) (hu : Continuous u) :
    Continuous fun a => A *ᵥ u a := by
  apply continuous_pi
  intro i
  exact (continuous_const (y := A i)).dotProduct hu

private theorem cont_moment (hu : Continuous u) (hv : Continuous v) (p : Probe) :
    Continuous fun a => moment (u a) (v a) p :=
  continuous_const.add (cont_cross continuous_const (hv.sub hu))

private theorem cont_pair (A : Tensor) (hu : Continuous u) (hv : Continuous v)
    (p q : Probe) : Continuous fun a => pair A (u a) (v a) p q := by
  have hm : Continuous fun a => center (u a) (v a) :=
    by unfold center; fun_prop
  have h := cont_action A (hv.sub hu)
  exact ((continuous_const.dotProduct (cont_cross h (cont_moment hm hu p))).sub
    (continuous_const.dotProduct (cont_cross h (cont_moment hm hv q)))).div_const 2

private theorem cont_vertex (hu : Continuous u) (hv : Continuous v) (p q : Point 2) :
    Continuous fun a => vertex (u a) (v a) p q := by
  unfold vertex
  fun_prop

end

private theorem cont_edge (A : Tensor) (p : Fin 3 → Probe) (i j k : Fin 3) :
    Continuous fun x : Fin 3 → Point 2 => edge A x p (x i) (x j) (x k) := by
  have hm : Continuous fun x : Fin 3 → Point 2 => center (x i) (x j) :=
    by unfold center; fun_prop
  have hw : Continuous fun x : Fin 3 → Point 2 =>
      (A *ᵥ ((1 / 6 : ℝ) • ((x i - x k) + (x j - x k)))) ⨯₃ (x j - x i) := by
    apply cont_cross
    · apply cont_action
      fun_prop
    · fun_prop
  have h (a b c : Fin 3) :=
    cont_vertex (cont_moment hm (continuous_apply a) (p a)) hw (p b).1 (p c).1
  exact (((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)).div_const 4

theorem continuous_weight (n : ℕ) (A : Tensor) (b : Fin n → Label) :
    Continuous (fun x => weight n A x b) := by
  by_cases h₂ : n = 2
  · subst n
    exact cont_pair A (continuous_apply 0) (continuous_apply 1) (probe (b 0)) (probe (b 1))
  by_cases h₃ : n = 3
  · subst n
    have h := cont_edge A (probe ∘ b)
    exact ((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)
  simp only [weight_zero h₂ h₃]
  exact continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
