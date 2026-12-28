module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Independent

/-! # First harmonic at an articulation vertex -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power


open MeasureTheory StatisticalMechanics PhaseDiagram XY NonGaussian

variable {I E : Type} {A B : Finset I} {u : Option I}

/-- Only the common vertex may occur on both sides. -/
def OnSide (A : Finset I) (u : Option I) : Prop :=
  ∀ i, u = some i → i ∈ A

def Within (g : Bridge.Graph (Option I) E) (A : Finset I) (e : E) : Prop :=
  OnSide A (g.left e) ∧ OnSide A (g.right e)

private theorem side_read (h : OnSide A u) {z w : I → Circle}
    (he : ∀ i ∈ A, z i = w i) : read u z = read u w := by
  cases u with
  | none => rfl
  | some i => exact he i (h i rfl)

private theorem side_depends [Fintype E] (g : Bridge.Graph (Option I) E) (J : E → ℝ)
    (h : ∀ e, J e ≠ 0 → Within g A e) : DependsOn (angleWeight (edge g) J 1) (A : Set I) := by
  intro z w he
  unfold angleWeight
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  by_cases hj : J e = 0
  · rw [hj,zero_mul,zero_mul]
  have hu := h e hj
  have hq : edge g e z = edge g e w := congrArg₂ (· / ·)
    (side_read hu.1 he) (side_read hu.2 he)
  rw [hq]

/-- Relative to the common angle the two families have independent
densities. This gives exact factorization of the harmonic. -/
theorem cut_moment [Fintype I] [DecidableEq I] [Fintype E]
    (g : Bridge.Graph (Option I) E) (hd : Disjoint A B)
    (h : ∀ e, Within g A e ∨ Within g B e)
    {i j : I} (hi : i ∈ A) (hj : j ∈ B) :
    moment g (some i) (some j) = moment g (some i) none * moment g none (some j) := by
  classical
  let J (e : E) := if Within g A e then g.coupling e else 0
  let L (e : E) := if Within g A e then 0 else g.coupling e
  have hsum : g.coupling = J + L := by
    funext e
    simp only [Pi.add_apply,J,L]
    split <;> simp
  have ha := side_depends (A := A) g J (fun e he =>
    of_not_not fun hn => he (ite_eq_right hn))
  have hb := side_depends (A := B) g L (fun e he =>
    (h e).resolve_left fun ht => he (ite_eq_left ht))
  rw [moment_comm g none (some j)]
  simp only [moment_relative,read,div_one,hsum]
  exact independent_harmonic hd ha hb hi hj
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
end
