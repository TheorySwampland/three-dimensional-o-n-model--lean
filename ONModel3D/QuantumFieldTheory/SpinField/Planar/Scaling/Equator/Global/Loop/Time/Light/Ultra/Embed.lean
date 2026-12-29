module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator

/-! # Extending an isometric map of bounded sections across two filters -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

variable {ι κ : Type*} {E : ι → Type*} {F : κ → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    (U : Ultrafilter ι) (V : Ultrafilter κ) (P : sections E →ₗ[ℂ] sections F)
    (h : ∀ x : sections E, ‖vector V (P x)‖ = ‖vector U x‖)

def embed : Space U E →ₗᵢ[ℂ] Space V F :=
  ((vector V).comp P).extendOfIsometry (dense_vector U) h

theorem embed_apply (x : sections E) :
    embed U V P h (vector U x) = vector V (P x) :=
  LinearMap.extendOfIsometry_eq _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
end
