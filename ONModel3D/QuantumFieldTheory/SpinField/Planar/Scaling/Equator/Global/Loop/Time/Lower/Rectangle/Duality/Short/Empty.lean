module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Signal.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Tax.Gram

/-! The trace of the empty short column is controlled by the real panel. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Recovery.Plane
open Balance.Heat.Board
open Matrix
open scoped Classical Kronecker

set_option synthInstance.maxSize 1024

set_option maxHeartbeats 500000 in
/-- With unit readings the four profiles give the square of the real panel Gram matrix. -/
theorem short_trace {X P : Type} [Fintype X] [Fintype P] [eqX : DecidableEq X]
    (D : Double X) (n b k : ℕ) (e : P × P ≃ (Fin b → D.Ports n 1))
    (w : Matrix P P ℝ) (L : ℕ) :
    let V := panel (D.layer n) (Layer.link (Layer.legs n) (D.diagonal n)) b k e (w ⊗ₖ w)
    (Side.blockTrace D n b k e w (fun _ _ => 1) L 0 0 0 0).re ≤ (V * Vᵀ).trace^2 := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  let _ : DecidableEq X := Classical.typeDecidableEq X
  let V := panel (D.layer n) (Layer.link (Layer.legs n) (D.diagonal n)) b k e (w ⊗ₖ w)
  have hf := Side.crossPair_empty D n b k e (w ⊗ₖ w) (early L 0) (early L 0)
  have hr := Side.crossPair_empty_transpose D n b k e (w ⊗ₖ w) (late L 0) (late L 0)
  change (Side.blockTrace D n b k e w (fun _ _ => 1) L 0 0 0 0).re ≤ (V * Vᵀ).trace^2
  simp only [Side.blockTrace,Side.profile,hf,hr]
  exact Average.Defect.Tax.complex_gram_square V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
