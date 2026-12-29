module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Panel.Identity

/-! Identify the squared weighted panel of a doubled spin board with the
trace of its open density against the doubled reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Matrix Balance.Heat.Board
open Scaling.Equator.Loop.Time.Lower
open scoped Classical Kronecker

variable {X P : Type} [Fintype X] [Fintype P]

set_option synthInstance.maxSize 1024 in
private theorem panel_trace_classical (D : Double X) (L k n : ℕ)
    (e : P ≃ (Fin L → D.Ports n 1)) (w : Matrix P P ℝ) :
    let V := Duality.panel (D.layer n) (Layer.link (Layer.legs n) (D.diagonal n)) L k e w
    (V*Vᵀ).trace =
      (((Time.active (D.layer n) L (2*k+1)).submatrix (e.prodCongr e) (e.prodCongr e)) * (w ⊗ₖ w)).trace := by
  let H : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ :=
    Layer.link (Layer.legs n) (D.diagonal n)
  have hH : Balance.reflected (D.layer n) = Hᵀ*H :=
    Layer.reflected_layer (D.weight n) (Layer.legs n)
      (Layer.openLegs n (D.bind 1) (D.bind 0)) (D.diagonal n) (D.weight_eq n)
  exact panel_trace_of_gram (I := D.Ports n 1) (J := D.SpinTable n) (K := D.Ports n 0)
    (D.layer n) H L k e w hH

set_option synthInstance.maxSize 1024 in
theorem panel_trace [eqX : DecidableEq X] (D : Double X) (L k n : ℕ)
    (e : P ≃ (Fin L → D.Ports n 1)) (w : Matrix P P ℝ) :
    let V := Duality.panel (D.layer n) (Layer.link (Layer.legs n) (D.diagonal n)) L k e w
    (V*Vᵀ).trace =
      (((Time.active (D.layer n) L (2*k+1)).submatrix (e.prodCongr e) (e.prodCongr e)) * (w ⊗ₖ w)).trace := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact panel_trace_classical D L k n e w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
