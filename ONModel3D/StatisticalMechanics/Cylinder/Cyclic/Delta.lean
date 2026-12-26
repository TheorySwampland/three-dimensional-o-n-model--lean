module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Definition
import Mathlib.Tactic

/-! Finite differences of one spin component along the two face diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {N L : ℕ+}

def delta (rev : Bool) (s : Diagonal.Site L) (k : ℕ) (i : Fin N)
    (σ : Diagonal.Site L → Spin N) : ℝ :=
  ∑ j : Fin (k+1), coeff k j * (σ (Diagonal.hop rev s j.val)).val i

theorem delta_zero (rev : Bool) (s : Diagonal.Site L) (i : Fin N)
    (σ : Diagonal.Site L → Spin N) : delta rev s 0 i σ = (σ s).val i := by
  simp [delta, coeff_zero, Diagonal.hop]

theorem continuous_delta (rev : Bool) (s : Diagonal.Site L) (k : ℕ) (i : Fin N) :
    Continuous (delta rev s k i) := by
  unfold delta
  fun_prop

theorem continuous_product (rev : Bool) {m : ℕ} (s : Fin m → Diagonal.Site L)
    (k : Fin m → ℕ) (i : Fin N) :
    Continuous (fun σ => ∏ j, delta rev (s j) (k j) i σ) :=
  continuous_finsetProd _ fun _ _ => continuous_delta _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
