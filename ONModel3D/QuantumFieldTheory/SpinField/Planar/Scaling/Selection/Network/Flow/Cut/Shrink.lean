module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Endpoint

/-! The marked entries factor through the quotient by the radial kernel at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

namespace Mark

variable {E K U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a : Mark E K} {z : E} {r : ℝ}

theorem inner_chain (ht : Symmetric a.T) (hz : a.T z = 0) (x y : E) (n : ℕ) :
    ⟪x+z,a.chain n y⟫_ℝ = ⟪x,a.chain n y⟫_ℝ := by
  rw [inner_add_left,chain_eq,Renew.marked]
  change ⟪x,a.T _⟫_ℝ + ⟪z,a.T _⟫_ℝ = _
  rw [← ht z,hz,inner_zero_left,add_zero]
  rfl

theorem chain_add (hz : a.T z = 0) (x : E) (n : ℕ) : a.chain n (x+z) = a.chain n x := by
  change (a.rest^n) (a.T (x+z)) = (a.rest^n) (a.T x)
  rw [map_add,hz,add_zero]

variable {b : U →L[ℝ] E} {c : E →L[ℝ] U}

/-- It suffices to verify the three bounds on a fixed inward dilation
of a dense class, even if the radial operator has a null space. -/
theorem observed_of_power [CompleteSpace E] (ht : Symmetric a.T)
    {s : Set E} (hs : Dense s) (m : ℕ)
    (h : ∀ y ∈ s, let x := (a.T^m) y
      (Decay r fun n => (a.g.prod c) (a.chain n x)) ∧
      (Decay r fun n => ⟪x,a.chain n x⟫_ℝ) ∧ Decay r (a.entries b (innerSL ℝ x))) :
    a.Observed b c r := by
  refine ⟨_,ht.dense hs m,?_⟩
  rintro _ ⟨y,hy,z,hz,rfl⟩
  have he : a.entries b (innerSL ℝ ((a.T^m) y+z)) =
      a.entries b (innerSL ℝ ((a.T^m) y)) := by
    funext n
    apply ContinuousLinearMap.ext
    intro w
    exact inner_chain ht hz _ ((a.f.coprod b) w) n
  simp only [he,chain_add hz,inner_chain ht hz]
  exact h y hy

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
