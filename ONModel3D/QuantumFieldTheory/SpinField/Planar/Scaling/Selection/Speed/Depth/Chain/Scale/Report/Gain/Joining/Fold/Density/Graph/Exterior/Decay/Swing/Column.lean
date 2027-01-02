module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Swing.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Bill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the geometric discount to both terms in each centered template before using the left row weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Swing

open Filter Finset Asymptotics Meet Network
open Network.Flow (Frame Tuning Wide Sphere pad)
open Network.Flow.Mark (Space Book)
open Selection.Path Selection.Path.Series
open Move Secant PowerSeries WordJet
open Meet.Resolvent (Sequence)
open Real (log exp)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {A B C₀ C W : ℝ} {v : Flow.Family} {g : Sphere} {k j n T M : ℕ}

variable {u : Wide} {f : Flow.Family → Direction}
local notation "P" => Flow.load F.ratio.val F.cost u.val

variable {i : Fin F.ends.count}

theorem column (h : Readable F u k W B C₀ f)
    (hf : Flow.Fit F) (ha : Flow.Room.Ample F N F.bound)
    (hC : 1 ≤ C₀) (hw : 1 ≤ W) (hs : F.diagram.size (pad v g) ≤ C₀*W)
    (hr : Time.extent F (v,g) ≤ C₀*W) (hj : (j:ℝ) ≤ B*W) :
    testNorm k 1 (f (Flow.join v (F.crown i ((v,g),j))) -
      f v * f (F.crown i ((v,g),j))) ≤ 2*exp (2*(rate F C₀+1)*W-log 2*j) := by
  obtain ⟨h₁,h₂⟩ := heights hw hr hj i
  obtain ⟨h₃,h₄⟩ := charges u hf ha hC hw hs i j
  have hp := positive F hC
  exact contrast hw (by positivity) (combine (h _ h₁) h₃) (controlled h ha hw hs hr)
    (combine (h _ h₂) h₄)

variable [Fintype κ]

def allowance (F : Frame κ) (C₀ : ℝ) := 2*(rate F C₀+1) + 2*Cost.weight F

theorem allowance_one (F : Frame κ) (hC : 1 ≤ C₀) : 1 ≤ allowance F C₀ := by
  unfold allowance
  linarith only [positive F hC,Cost.one F]

theorem falls (h : Readable F u k W B C₀ f)
    (hf : Flow.Fit F) (ha : Flow.Room.Ample F N F.bound)
    (hC : 1 ≤ C₀) (hw : 1 ≤ W) (hT : (T:ℝ) ≤ B*W)
    (hs : F.diagram.size (pad v g) ≤ C₀*W) (hr : Time.extent F (v,g) ≤ C₀*W) :
    Falls k T (allowance F C₀*W) (log 2) (fun j i =>
      ∑ d, F.ends.left i d • (f (Flow.join v (F.crown d ((v,g),j))) -
        f v * f (F.crown d ((v,g),j)))) ∧
      testNorm k 1 (f v) ≤ exp (allowance F C₀*W) := by
  constructor
  · intro j hj i
    refine le_trans (Cost.weighted (Cost.left F i) (by positivity) ?_)
      (scaled (Cost.one F) hw (rate F C₀+1) (log 2*j))
    intro d
    exact column h hf ha hC hw hs hr ((Nat.cast_le.mpr hj.le).trans hT)
  refine (controlled h ha hw hs hr).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hw)))
  unfold allowance
  linarith only [positive F hC,Cost.one F]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Swing
end
