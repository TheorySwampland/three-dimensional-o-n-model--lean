module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Column

/-! Only energies labelled by a nonzero eigenvalue contribute to the
integrated column product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

theorem part_off (hβ : 0 ≤ β) (hb : 0 < b) {z : ℂ} (hz : z ∉ Set.range (value b))
    (n : ℕ) (s : Layer N L) : part β z (strip N L β n s) = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ),inner_strip,off_value hβ hb hz,
    ContinuousMap.zero_apply,mul_zero]

def read (β : ℝ) (j k : ℕ) (u : Layer N L ≃ₜ Layer N L) (z : ℂ) :=
  ∫ s, ⟪part β z (strip N L β j (u s)),part β z (strip N L β k s)⟫_ℂ ∂law N L

theorem sum_read (hβ : 0 ≤ β) (hb : 0 < b) (j k : ℕ) (u : Layer N L ≃ₜ Layer N L) :
    HasSum (fun E => read β j k u (value b E))
      (∫ s, ⟪strip N L β j (u s),strip N L β k s⟫_ℂ ∂law N L) := by
  have hz (z : ℂ) (hz : z ∉ Set.range (value b)) : read β j k u z = 0 := by
    simp only [read,part_off hβ hb hz,inner_zero_left,integral_zero]
  exact ((value_injective hb).hasSum_iff hz).mpr
    (integrated β ((continuous_strip N L β j).comp u.continuous) (continuous_strip N L β k))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
