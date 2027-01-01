module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Push

/-! Normal probes pass the unordered comparison through the infinite sum of positive shifts. -/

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

def Aligned (η : Wide) (g : Group3) (x y : Line E) : Prop :=
  ∀ n, Same η (Cube.push g (x n)) (y n)

set_option maxHeartbeats 1000000
namespace Aligned

variable {x y z w : Line (Mass F u)}

theorem add (hx : Aligned η g x y) (hz : Aligned η g z w) : Aligned η g (x+z) (y+w) := by
  intro n
  change Same η (Cube.push g (x n + z n)) (y n + w n)
  rw [map_add]
  exact (hx n).add (hz n)

theorem atom {x y : E} (hx : Same η (Cube.push g x) y) :
    Aligned η g (Line.atom x) (Line.atom y) := by
  intro n
  rw [Line.atom_apply,Line.atom_apply]
  split
  · exact hx
  rw [map_zero]
  exact .refl _

theorem coefficient {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : ℕ → D →L[ℝ] D) {T : Line D →L[ℝ] Line D}
    (hT : HasSum (fun j : ℕ => Line.move ((j:ℤ)+1) (A j)) T) (z : Line D) (n : ℤ) :
    HasSum (fun j => A j (z (n-((j:ℤ)+1)))) (T z n) :=
  (BoundedContinuousFunction.evalCLM ℝ n).hasSum
    ((ContinuousLinearMap.apply ℝ (Line D) z).hasSum hT)

theorem sum {a b : ℕ → E} {x y : E}
    (ha : HasSum a x) (hb : HasSum b y) (hh : ∀ j, Same η (Cube.push g (a j)) (b j)) :
    Same η (Cube.push g x) y := by
  intro L ht hp
  refine ((L.comp (Cube.push g)).hasSum ha).unique ((L.hasSum hb).congr_fun fun j => ?_)
  exact hh j L ht hp

include h in
theorem positive (hx : Aligned η g x y) (a : ℝ) :
    Aligned η g ((a • h.positive) x) ((a • h.positive) y) := by
  intro n
  change Same η (Cube.push g (a • h.positive x n)) (a • h.positive y n)
  rw [map_smul]
  apply Same.smul
  have he : HasSum (fun j : ℕ => Line.move ((j:ℤ)+1) (h.advance j)) h.positive :=
    h.summable.hasSum
  refine sum (coefficient h.advance he x n) (coefficient h.advance he y n) fun j => ?_
  rw [Cube.push_advance]
  exact (hx _).advance h j

end Aligned

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
