module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Square.Cross

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Close.Norm

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Tax.Gram

/-! The short column with no probes is paid for by the squared single-aperture value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024

namespace Side

open Equator.Loop.Time.Lower.Duality.Side (pulse)

variable {X P : Type} [Fintype X]
  (D : Double X) (n b k : ℕ) (q : P ≃ (Fin b → D.Ports n 1))

theorem loaded_empty : loaded β D n (fun _ _ => 1) = step β D n := by
  ext u v
  exact mul_one _

/-- An insertion with unit reading leaves the half walk equal to the real
panel amplitude, at every insertion time. -/
theorem line_empty (t : ℕ) (z : P × Still D n b k) :
    line β D n b k q (loaded β D n (fun _ _ => 1)) t z =
      (half (Strip.Board.Double.layer β D n) (tip β D n) b k q z).map Complex.ofReal := by
  have hz : mark (step β D n) (step β D n) t = (fun _ => step β D n) := by
    funext i
    simp only [mark, ite_self]
  rw [line, loaded_empty, hz]
  exact bare_eq β D n b k q z

variable [Fintype P]

/-- Pairing two empty half walks over the common idle labels gives the
complexification of the weighted real panel. -/
theorem crossPair_empty (w : Matrix P P ℝ) (t t' : ℕ) :
    crossPair (withIdle (Still D n b k) w)
      (line β D n b k q (loaded β D n (fun _ _ => 1)) t)
      (line β D n b k q (loaded β D n (fun _ _ => 1)) t') =
      (emptyPanel β D n b k q w).map Complex.ofReal := by
  rw [funext (line_empty β D n b k q t), funext (line_empty β D n b k q t')]
  change paired (withIdle (Still D n b k) w)
    (fun z => (half (Strip.Board.Double.layer β D n) (tip β D n) b k q z).map Complex.ofReal) = _
  rw [paired_real]
  exact congrArg (fun M : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ =>
    M.map Complex.ofReal) (close_weight (Strip.Board.Double.layer β D n) (tip β D n) _ b k q w (tip_eq β D n))

/-- The same empty pairing with both walks running in the reversed order. -/
theorem crossPair_empty_transpose (w : Matrix P P ℝ) (t t' : ℕ) :
    crossPair (withIdle (Still D n b k) w)
      (line β D n b k q (loaded β D n (fun _ _ => 1))ᵀ t)
      (line β D n b k q (loaded β D n (fun _ _ => 1))ᵀ t') =
      (emptyPanel β D n b k q w).map Complex.ofReal := by
  have h : (loaded β D n (fun _ _ => 1))ᵀ = loaded β D n (fun _ _ => 1) := by
    rw [loaded_empty, step_symm]
  rw [h]
  exact crossPair_empty β D n b k q w t t'

end Side

open Equator.Loop.Time.Lower.Duality.Side (pulse)
open Planar.Recovery.Plane.Defect.Cell (board faces)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active)

set_option maxHeartbeats 500000 in
/-- With unit readings the four profiles give the square of the real panel Gram matrix. -/
theorem short_trace {X P : Type} [Fintype X] [Fintype P] [eqX : DecidableEq X]
    (D : Double X) (n b k : ℕ) (e : P × P ≃ (Fin b → D.Ports n 1))
    (w : Matrix P P ℝ) (L : ℕ) :
    let V := panel (Strip.Board.Double.layer β D n) (Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n)) b k e (w ⊗ₖ w)
    (Side.blockTrace β D n b k e w (fun _ _ => 1) L 0 0 0 0).re ≤ (V * Vᵀ).trace^2 := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  let _ : DecidableEq X := Classical.typeDecidableEq X
  let V := panel (Strip.Board.Double.layer β D n) (Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n)) b k e (w ⊗ₖ w)
  have hf := Side.crossPair_empty β D n b k e (w ⊗ₖ w) (early L 0) (early L 0)
  have hr := Side.crossPair_empty_transpose β D n b k e (w ⊗ₖ w) (late L 0) (late L 0)
  change (Side.blockTrace β D n b k e w (fun _ _ => 1) L 0 0 0 0).re ≤ (V * Vᵀ).trace^2
  simp only [Side.blockTrace,Side.profile,hf,hr]
  exact Equator.Loop.Time.Lower.Average.Defect.Tax.complex_gram_square V

set_option maxHeartbeats 800000 in
/-- The cylinder with no readings contributes at most the square of the
single-aperture value for the same boundary weight. -/
theorem short (d a b₀ c : ℕ+) (b k n : ℕ) (w : Matrix (Active d b n) (Active d b n) ℝ)
    {L m : ℕ} [NeZero m] (hL : 0 < L) (hl : k+b+k+1 = 2*L)
    (h : m = k+b+k+1+(k+b+k+1)+(k+b+k+1+(k+b+k+1))) :
    ∑ x, ∑ y, Thread.price w x * Thread.price w y *
      ∑ U : Space.Rect n m d b₀, Strip.Board.Space.cylinder β U *
        Strip.Board.Space.cover β (Thread.label d b k n h x) (Space.horizontal U false) *
        Strip.Board.Space.cover β (Thread.label d b k n h y) (Space.horizontal U true) ≤
      (Strip.Stretch.Single.value β d a b₀ c b (2*k+1) n w)^2 := by
  have hz : (0 : ℤ).natAbs < L := hL
  have hsum := rect_sum β d a b₀ c b k n w (fun _ _ => 1) hl h hz hz hz hz
  have hpulse (i : ℕ) (u v : (board d a b₀ c false).Tables n) :
      pulse (board d a b₀ c false) n (fun _ _ => 1) L 0 0 0 0 i u v = 1 := by
    simp only [pulse,ite_self,star_one,mul_one]
  have hre := congrArg Complex.re hsum
  simp only [hpulse,Finset.prod_const_one,mul_one,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.ofReal_re] at hre
  refine hre.symm.trans_le ((short_trace β (board d a b₀ c false) n b k
    (faces d a b₀ c false b n) w L).trans_eq ?_)
  exact congrArg (fun x : ℝ => x^2)
    (Strip.Stretch.Single.value_panel β d a b₀ c b n k w).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
