module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inverse

/-! Finite renewal and each unweighted forward step preserve the same signed comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Slot (Room Line)
variable {γ a : ℝ} (h : Room F u η γ)
local notation "E" => Mass F u

open Calibration.High (renewal raw)
open Eliminate (low)
open Experiment.Price (rotate)
open Slot (Block)
open scoped Ring
open Critical
variable [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {B : Mass F u →L[ℝ] κ → ℝ} {P : (κ → ℝ) →L[ℝ] Mass F u} {D : Block κ}
    (hc : Coupling sp e η P B)
    (ht : ∀ g, Commute (rotate sp e g) D)

omit [Fintype κ] in
include h in
theorem Same.marked {x y : E} (hx : Same η (Cube.push g x) y) (a : ℝ) (n : ℕ) :
    Same η (Cube.push g ((a • h.advance n) x)) ((a • h.advance n) y) := by
  rw [_root_.smul_apply,_root_.smul_apply,map_smul,Cube.push_advance]
  exact (hx.advance h n).smul a

set_option maxHeartbeats 1200000
include hc ht in
theorem transforms_run (a : ℝ) (n : ℕ) :
    Transforms η (renewal (fun j => a • h.advance j) P D B n) := by
  intro g x y hx
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [renewal]; exact hx
    | succ n =>
      rw [renewal,_root_.add_apply,_root_.add_apply,_root_.sum_apply,_root_.sum_apply,
        map_add,map_sum]
      refine (hx.marked h _ _).add (same_sum fun j _ => ?_)
      simp only [ContinuousLinearMap.comp_apply]
      apply Same.marked
      rw [hc.read g (ih (n-j) (by omega))]
      have he (z : κ → ℝ) : D (rotate sp e g z) = rotate sp e g (D z) :=
        congrArg (fun T : Block κ => T z) (ht g).eq.symm
      rw [he]
      exact hc.front _ _

variable (c : Slot.Placement F u)

include ht in
theorem transforms_raw (hc : Coupling sp e η (c.column η) B) (a : ℝ) (n : ℕ) :
    Transforms η (raw h c a (D⁻¹ʳ) B n) := by
  intro g x y hx
  rw [raw,_root_.smul_apply,_root_.smul_apply,map_smul]
  exact (transforms_run h sp e hc (fun i => inverse_commutes (ht i)) a n g x y hx).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
