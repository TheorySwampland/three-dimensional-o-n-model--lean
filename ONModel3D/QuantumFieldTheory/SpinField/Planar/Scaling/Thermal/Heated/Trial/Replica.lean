module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Frame

/-! Both copies are evaluated on the original lattice. The finite
enumeration of each product of windows has no effect on its charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Critical Heat Quadrature Set
open Heat.Diagonal (Positions)
open QFTInfra.Foundation (Point)

variable {m : ℕ} {K : Fin m → Set (Point 2)}

def tile (hK : ∀ i, IsCompact (K i)) (a : Spacing) : Grid K :=
  (Quadrature.grid hK a (fun _ => id) (fun _ => continuous_id)).choose

theorem index (hK : ∀ i, IsCompact (K i)) (a : Spacing) (x : Position m) :
    (tile hK a).index x = Collision.cell a ∘ x := by
  funext i
  rw [Grid.index,tile,(Quadrature.grid hK a (fun _ => id) (fun _ => continuous_id)).choose_spec]
  rfl

def reverse (l : Fin m → Bool) := fun i => !(l i)

theorem inverted (l : Fin m → Bool) (x : Fin m → Site) :
    Sign.charge (reverse l) x = (Sign.charge l x)⁻¹ := by
  simp only [Sign.charge,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he (b : Bool) (y : Site) : Sign.single (!b) y = (Sign.single b y)⁻¹ := by
    cases b <;> simp [Sign.single]
  exact he (l i) (x i)

theorem doubled (l r : Fin m → Bool) (a : Spacing) (z : Positions (Fin m)) :
    Sign.charge (Fin.append l r) (Collision.cell a ∘ both z) =
      Sign.charge l (Collision.cell a ∘ first z) *
      Sign.charge r (Collision.cell a ∘ second z) := by
  rw [Sign.charge,Fin.prod_univ_add]
  simp only [Sign.charge,both,Function.comp_apply,Fin.append_left,Fin.append_right]

theorem difference (l : Fin m → Bool) (a : Spacing) (z : Positions (Fin m)) :
    Sign.charge (Fin.append l (reverse l)) (Collision.cell a ∘ both z) =
      Sign.charge l (Collision.cell a ∘ first z) /
      Sign.charge l (Collision.cell a ∘ second z) := by
  rw [doubled,inverted,div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
