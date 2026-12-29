module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Orbit

/-! Uniform magnetic displacement from a family of localized four-hole charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter
open Recovery.Plane.Arm.Product (Chart)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Classical

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    {q : Chart (Fin 4) C X}
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : H} {j : E →ₗᵢ[ℂ] H} (e : Recovery.Plane.Arm.Product.Coordinates q Ω j)
    {f g : C → Phase}

/-- The complete group of balanced phases, transported to the physical representation. -/
def actions : Subgroup (Motion H) where
  carrier := {u | ∃ f : C → Phase, ∃ hf : Admissible q f, u = act e hf}
  one_mem' := ⟨1,admissible_one q,(act_one e).symm⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.mul hg,(act_mul e hf hg).symm⟩
  inv_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.inv,(act_inv e hf).symm⟩

theorem fixed_actions (h : Sections q) (x : H) (hx : ∀ u : actions e, u.val x = x) :
    x ∈ range j :=
  act_fixed e h x fun f hf => hx ⟨_,f,hf,rfl⟩

open Light.Symmetry (Inside Frames)
open Recovery.Plane.Arm.Product (Code)

variable [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}

/-- It suffices to localize each balanced phase in a single four-hole
chart for each frame. Neither its labels nor its choices of phases need
be matched to the choices in any other frame. -/
theorem frames_of_charts (hc : IsClosed (range j))
    (h : ∀ r : ℝ, 0 < r → ∃ q : Chart (Fin 4) Code Code,
      ∃ e : Recovery.Plane.Arm.Product.Coordinates q Ω j,
        Sections q ∧ e.In D ∧ ∀ f, ∀ hf : Admissible q f, Inside M D r (act e hf)) :
    Frames Ω M j D := by
  apply frames_of_subgroup hc
  intro r hr
  obtain ⟨q,e,hs,hd,hi⟩ := h r hr
  refine ⟨actions e,?_,fixed_actions e hs⟩
  rintro ⟨u,f,hf,rfl⟩
  exact ⟨act_mem e hd hf,act_vacuum e hs hf,hi f hf⟩

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
