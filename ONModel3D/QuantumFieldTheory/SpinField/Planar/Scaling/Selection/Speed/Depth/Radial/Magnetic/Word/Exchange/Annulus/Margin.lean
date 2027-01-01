module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve enough room for translation by a full reference length and retain the exponential lower diameter from the common placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Survey (extentBox thickness shell Index stop ring)
open Layout (budget diameter inner outer)
open Expense (Position pointKernel)
open Recovery.Layer.Band.Tree (extent combine)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m g j d t H : ℕ} {K : Channel (width m) A}
    {p u x : Site} {a a' : Signal.Mark} {ρ : Spacing}
    {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "c" => Entry.cost 1 j
local notation "D" => (inner m j d p : Set Site)

open Network Network.Diagram
open Magnetic.Word.Geometry (Allowed scene loc unit Ready)
open QFTInfra.Foundation (radius)
open Contact (Words marks)
open Network.Flow.Mark (Book)
variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {τ : F.Tone}
    {w : Words τ} {ε : ℝ}

theorem floored (h : Layout.Placed m 1 j d p) :
    exp (Real.log (width m)/2*j) ≤ d := by
  have h₁ := h.fits.2.1
  have h₂ := h.room.width_le
  have h₃ := h.room.minimum
  have hd : width m^j ≤ d^2 :=
    (Nat.le_mul_of_pos_left _ (by unfold Contact.sizeBox; positivity)).trans
      (Nat.sqrt_lt'.mp (by omega : Nat.sqrt (Contact.sizeBox m * width m^j) < d)).le
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [sq,← Real.exp_add,
    show Real.log (width m)/2*j+Real.log (width m)/2*j = (j:ℝ)*Real.log (width m) by ring,
    Real.exp_natCast_mul,Real.exp_log (Nat.cast_pos.mpr (width_pos _))]
  exact_mod_cast hd

theorem margin (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hw : Ready ε τ j w) (h : Expense.Record K g j (marks b τ j w))
    (i : Index (marks b τ j w)) :
    let z := (marks b τ j w).get i
    ‖z.1‖ + (z.2.1:ℝ) + 2*(width m:ℝ) ≤ Layout.smallBox m j := by
  let u := Target.atom w i
  have hu : Allowed u := hw.safe.allowed _ (Target.atom_mem i)
  have hs : radius (Signal.place F.ratio.val (scene τ) u) ≤ 8*F.period := by
    have he : ∃ v : Cut.Atom (Contact.form τ), Allowed v := ⟨u,hu⟩
    rw [Signal.place,Signal.shift,dite_eq_left he]
    exact Annulus.span hA _ _ hu he.choose_spec
  have hp : ‖((marks b τ j w).get i).1‖ ≤ ((1+8*width m*width m^j:ℕ):ℝ) := by
    rw [Layout.located hw,Layout.point,Short.mark_eq _ _ _ _ hu]
    have hh := Signal.bound (Signal.step F j)
      (b := 8*F.period/9) (hs.trans_eq (by ring))
    refine (mem_box_norm.mp hh).trans (Nat.cast_le.mpr (Nat.ceil_le.mpr ?_))
    change ((F.period^j)⁻¹+9*(8*F.period/9))/(F.period^j)⁻¹ ≤ _
    rw [hm,add_div,div_self (by have := width_pos m; positivity),div_inv_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  have he : 1+2*width m ≤ width m^j := by
    have hb := h.base
    have hj := h.large
    refine (show 1+2*width m ≤ 4*width m by omega).trans ?_
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < width m) (by omega : 3 ≤ j))
    rw [pow_succ _ 2]
    exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left hb 2))
  dsimp only
  refine (add_le_add (add_le_add hp (Nat.cast_le.mpr (h.upper i))) le_rfl).trans ?_
  exact_mod_cast (by unfold Layout.smallBox; rw [add_mul,one_mul]; linarith only [he] :
    1+8*width m*width m^j + width m*width m^j + 2*width m ≤ Layout.smallBox m j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
