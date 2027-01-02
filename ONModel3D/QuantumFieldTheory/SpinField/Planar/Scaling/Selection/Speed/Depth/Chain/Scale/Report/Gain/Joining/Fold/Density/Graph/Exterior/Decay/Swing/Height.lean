module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Swing.Arithmetic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the old diagram and both exterior templates over one admissible time range. -/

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

def span (F : Frame κ) (B C₀ : ℝ) :=
  max (log 2+C₀) (Control.span F (max C₀ B))

theorem span_pos (F : Frame κ) (B : ℝ) (hc : 1 ≤ C₀) : 0 ≤ span F B C₀ :=
  le_max_of_le_left (add_nonneg (Real.log_nonneg one_le_two) (zero_le_one.trans hc))

theorem heights (hw : 1 ≤ W) (hv : Time.extent F (v,g) ≤ C₀*W)
    (hj : (j:ℝ) ≤ B*W) (i : Fin F.ends.count) :
    Time.height F (Flow.join v (F.crown i ((v,g),j))) ≤ span F B C₀ * W ∧
    Time.height F (F.crown i ((v,g),j)) ≤ span F B C₀ * W := by
  have hn := zero_le_one.trans hw
  obtain ⟨h₁,h₂⟩ := Control.heights hw
    (hv.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ B) hn))
    (hj.trans (mul_le_mul_of_nonneg_right (le_max_right C₀ B) hn)) i
  have hl := mul_le_mul_of_nonneg_right
    (le_max_right (log 2+C₀) (Control.span F (max C₀ B))) hn
  exact ⟨h₁.trans hl,h₂.trans hl⟩

variable {u : Wide} {f : Flow.Family → Direction}
local notation "P" => Flow.load F.ratio.val F.cost u.val

def Readable (F : Frame κ) (u : Wide) (k : ℕ) (W B C₀ : ℝ) (f : Flow.Family → Direction) : Prop :=
  ∀ z : Flow.Family, Time.height F z ≤ span F B C₀*W →
    testNorm k 1 (f z) ≤ Flow.load F.ratio.val F.cost u.val z * exp W

theorem controlled (h : Readable F u k W B C₀ f) (ha : Flow.Room.Ample F N F.bound)
    (hw : 1 ≤ W) (hs : F.diagram.size (pad v g) ≤ C₀*W) (hr : Time.extent F (v,g) ≤ C₀*W) :
    testNorm k 1 (f v) ≤ exp ((rate F C₀+1)*W) := by
  have hh : Time.height F v ≤ span F B C₀ * W := by
    refine ((Time.enclosed_pad F v g).bound (Time.height_nonneg ..)).trans ?_
    refine (add_le_add (le_mul_of_one_le_right (Real.log_nonneg one_le_two) hw) hr).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hw)
  simpa only [Nat.cast_zero,mul_zero,sub_zero] using combine (h v hh) (old u ha hw hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Swing
end
