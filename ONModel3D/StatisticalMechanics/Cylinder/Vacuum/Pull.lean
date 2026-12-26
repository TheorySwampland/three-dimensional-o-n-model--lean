module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Equivariance

/-! The pullback acts linearly on each eigenspace of the transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

variable (u : Layer N L ≃ₜ Layer N L)

def pullMap : Module.End ℂ (Wave N L) where
  toFun := pull u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullMap_apply (f : Wave N L) : pullMap u f = pull u f := rfl

theorem pullMap_commute (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) :
    Commute (pullMap u) (B N L β) :=
  LinearMap.ext fun f => (B_pull u hu hk f).symm

theorem pullMap_mem (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) {z : ℂ} {f : Wave N L}
    (hf : f ∈ Module.End.eigenspace (B N L β) z) :
    pullMap u f ∈ Module.End.eigenspace (B N L β) z := by
  rw [Module.End.mem_eigenspace_iff] at hf ⊢
  rw [pullMap_apply, B_pull u hu hk, hf]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
