module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Weighted

/-! The six groups of numbers read from a marked table, including the unshifted direct reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

variable {κ J X : Type} [CommRing J] [AddCommGroup X] [Module J X]

/-- The zero entries are unshifted. All positive entries use indices
one less than the number of radial steps. -/
@[ext] structure Record (κ J : Type) [CommRing J] where
  gram : Module.End J (κ → J)
  step : ℕ → Module.End J (κ → J)
  source : ℕ → κ → J
  base : J
  direct : ℕ → J
  edge : ℕ → (κ → J) →ₗ[J] J

namespace Chain

variable (a : Chain κ J X) (x : X) (O : X →ₗ[J] J)

def record : Record κ J where
  gram := a.gram
  step := a.step
  source n := a.G (a.marked n x)
  base := O x
  direct n := O (a.marked n x)
  edge := a.edge O

theorem weighted_source (c : J) (n : ℕ) :
    ((a.weighted c).record x O).source n = c^(n+1) • a.G (a.marked n x) := by
  change a.G ((a.weighted c).marked n x) = _
  rw [weighted_marked,map_smul]

theorem weighted_step (c : J) (n : ℕ) (y : κ → J) :
    ((a.weighted c).record x O).step n y = c^(n+1) • a.step n y := by
  change a.G ((a.weighted c).marked n (a.F y)) = _
  rw [weighted_marked,map_smul]
  rfl

theorem weighted_direct (c : J) (n : ℕ) :
    ((a.weighted c).record x O).direct n = c^(n+1) * O (a.marked n x) := by
  change O ((a.weighted c).marked n x) = _
  rw [weighted_marked,map_smul,smul_eq_mul]

theorem weighted_edge (c : J) (n : ℕ) (y : κ → J) :
    ((a.weighted c).record x O).edge n y = c^(n+1) * a.edge O n y := by
  change O ((a.weighted c).marked n (a.F y)) = _
  rw [weighted_marked,map_smul,smul_eq_mul]
  rfl

end Chain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
