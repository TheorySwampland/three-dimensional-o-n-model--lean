module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Square.Cross
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Close.Norm

/-! # The paired empty half paths are the complexification of the real panel -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Matrix
open Recovery.Plane.Balance.Heat.Board
open scoped Classical

set_option synthInstance.maxSize 1024

variable {X P : Type} [Fintype X]
  (D : Double X) (n b k : ℕ) (q : P ≃ (Fin b → D.Ports n 1))

theorem loaded_empty : loaded D n (fun _ _ => 1) = step D n := by
  ext u v
  exact mul_one _

/-- An insertion with unit reading leaves the half walk equal to the real
panel amplitude, at every insertion time. -/
theorem line_empty (t : ℕ) (z : P × Still D n b k) :
    line D n b k q (loaded D n (fun _ _ => 1)) t z =
      (half (D.layer n) (tip D n) b k q z).map Complex.ofReal := by
  have hz : mark (step D n) (step D n) t = (fun _ => step D n) := by
    funext i
    simp only [mark, ite_self]
  rw [line, loaded_empty, hz]
  exact bare_eq D n b k q z

variable [Fintype P]

/-- Pairing two empty half walks over the common idle labels gives the
complexification of the weighted real panel. -/
theorem crossPair_empty (w : Matrix P P ℝ) (t t' : ℕ) :
    crossPair (withIdle (Still D n b k) w)
      (line D n b k q (loaded D n (fun _ _ => 1)) t)
      (line D n b k q (loaded D n (fun _ _ => 1)) t') =
      (emptyPanel D n b k q w).map Complex.ofReal := by
  rw [funext (line_empty D n b k q t), funext (line_empty D n b k q t')]
  change paired (withIdle (Still D n b k) w)
    (fun z => (half (D.layer n) (tip D n) b k q z).map Complex.ofReal) = _
  rw [paired_real]
  exact congrArg (fun M : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ =>
    M.map Complex.ofReal) (close_weight (D.layer n) (tip D n) _ b k q w (tip_eq D n))

/-- The same empty pairing with both walks running in the reversed order. -/
theorem crossPair_empty_transpose (w : Matrix P P ℝ) (t t' : ℕ) :
    crossPair (withIdle (Still D n b k) w)
      (line D n b k q (loaded D n (fun _ _ => 1))ᵀ t)
      (line D n b k q (loaded D n (fun _ _ => 1))ᵀ t') =
      (emptyPanel D n b k q w).map Complex.ofReal := by
  have h : (loaded D n (fun _ _ => 1))ᵀ = loaded D n (fun _ _ => 1) := by
    rw [loaded_empty, step_symm]
  rw [h]
  exact crossPair_empty D n b k q w t t'

/-- Use the decidable index of the actual board directly in the real panel. -/
theorem crossPair_empty_panel [eqX : DecidableEq X] (w : Matrix P P ℝ) (t t' : ℕ) :
    crossPair (withIdle (Still D n b k) w)
      (line D n b k q (loaded D n (fun _ _ => 1)) t)
      (line D n b k q (loaded D n (fun _ _ => 1)) t') =
      (panel (D.layer n) (Layer.link (Layer.legs n) (D.diagonal n)) b k q w).map Complex.ofReal := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact crossPair_empty D n b k q w t t'

theorem crossPair_empty_panel_transpose [eqX : DecidableEq X] (w : Matrix P P ℝ) (t t' : ℕ) :
    crossPair (withIdle (Still D n b k) w)
      (line D n b k q (loaded D n (fun _ _ => 1))ᵀ t)
      (line D n b k q (loaded D n (fun _ _ => 1))ᵀ t') =
      (panel (D.layer n) (Layer.link (Layer.legs n) (D.diagonal n)) b k q w).map Complex.ofReal := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact crossPair_empty_transpose D n b k q w t t'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
