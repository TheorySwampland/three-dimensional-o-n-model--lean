module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Commute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local reversal acts on the actual template masses and commutes with each marked shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged bandTurn)
open Mark (negative)
open scoped Classical RealInnerProductSpace

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p₀ : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))

variable {F : Frame κ} {b : Mark.Book κ}
    {c : κ → Label b.lo b.hi →₀ ℝ} {d : κ → Mobius.Table.Outside →₀ ℝ}
    (he : F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (hd : b.right = averaged s.system s.orthogonal e d)

open Slot (Room Mass Local Placement point)
open Mark.Orbit (polarity push push_point)
open Letter.Period.Magnetic
open Recovery.Letter.Restart.Symmetry (Signed)

variable {u γ : ℝ} {η : Wide}

theorem plain (w : Family) (hw : Plain w) : polarity negative w = (-1:ℝ)^w.1 := by
  unfold Plain at hw
  simp [polarity,hw,negative,Signed.sign]

omit [Fintype κ] in
theorem advance (h : Room F u η γ) (n : ℕ) (x : Mass F u) :
    push negative (h.advance n x) = h.advance n (push negative x) := by
  apply N.ext
  intro f
  have ha : Initial.Tested (fun z => N.eval _ (push negative (h.advance n z)) f) :=
    Initial.Normal.advance h n (Mark.Orbit.pull negative f)
  have hb : Initial.Tested (fun z => N.eval _ (h.advance n (push negative z)) f) :=
    by
      obtain ⟨T,hT⟩ := Initial.Normal.advance h n f
      exact ⟨Mark.Orbit.pull negative T,fun y => hT _⟩
  refine congrFun (ha.ext_point η hb fun w => ?_) x
  have hp : polarity negative (Slot.armLabel h.fit h.upper h.lower n w).val =
      polarity negative w.val := Calibration.Symmetry.Cube.sign_arm (1,negative) h n w
  rw [h.advance_point,(push negative).map_smul,push_point,push_point,(h.advance n).map_smul,
    Coordinate.turn_neg,Coordinate.turn_neg,h.advance_point,hp,smul_comm]

include he hc in
theorem column (p : Placement F u) (η : Wide) (v : κ → ℝ) :
    push negative (p.column η v) = p.column η (V s e v) := by
  let w (j : Fin F.ends.count) : Local F u := ⟨_,p.localWord j⟩
  have hp (j : Fin F.ends.count) : push negative (point η (w j)) =
      (-1:ℝ)^(F.ends.inner j).size • point η (w j) := by
    rw [push_point,Coordinate.turn_neg,plain _ (F.lowWord_plain j)]
    rfl
  rw [p.column_apply,p.column_apply]
  change push negative (∑ i, v i • ∑ j, F.ends.right i j • point η (w j)) = _
  simp only [map_sum,map_smul,hp]
  exact columns s e he hc (fun j => point η (w j)) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
