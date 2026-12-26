module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Definition

/-! The canonical dyadic representatives of a separated configuration.
The physical normalization is the full-mesh complex two-point unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter NonGaussian QFTInfra.Foundation
open NonGaussian.Harmonic (Label)

def signs (k l : ℕ) : Fin k ⊕ Fin l → Label :=
  Sum.elim (fun _ => .plus) (fun _ => .minus)

theorem simple_signs (k l : ℕ) : Simple (signs k l) := by
  rintro (_|_)
  · exact Or.inl rfl
  · exact Or.inr rfl

def canonical (ν : State) (z : UnitFn) {k l : ℕ} (x : Fin k → Point 2)
    (y : Fin l → Point 2) (n : ℕ) : ℝ :=
  read ν z (signs k l) n (Harmonic.Spatial.index n ∘ Sum.elim x y)

def kernel (ν : State) (z : UnitFn) {k l : ℕ} (x : Fin k → Point 2)
    (y : Fin l → Point 2) : ℝ :=
  limUnder atTop (canonical ν z x y)

def list (ν : State) (z : UnitFn) (P N : List (Point 2)) : ℝ := kernel ν z P.get N.get

theorem list_ofFn (ν : State) (z : UnitFn) {k l : ℕ}
    (x : Fin k → Point 2) (y : Fin l → Point 2) :
    list ν z (List.ofFn x) (List.ofFn y) = kernel ν z x y := by
  let T := Σ n : ℕ, Fin n → Point 2
  let F : T → T → ℝ := fun a b => kernel ν z a.2 b.2
  have he {m : ℕ} (u : Fin m → Point 2) :
      (⟨(List.ofFn u).length, (List.ofFn u).get⟩ : T) = ⟨m,u⟩ :=
    Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn u i)
  unfold list
  have h := congrArg₂ F (he x) (he y)
  dsimp only [F] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
end
