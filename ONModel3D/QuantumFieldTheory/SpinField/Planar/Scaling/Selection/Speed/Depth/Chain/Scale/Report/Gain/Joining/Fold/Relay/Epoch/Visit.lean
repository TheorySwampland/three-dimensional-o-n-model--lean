module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Axis.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same physical cluster and shifted visit as the magnetic graph, without prescribing a fixed terminal shape. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch

open Critical NonGaussian Filter MeasureTheory Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Weight (actual)
open scoped Topology

variable {m L s j n i B : ℕ} {R r : Spacing}
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {U : Set (FieldLaw 2)}

variable {H : ℝ → ℝ} {β : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hm : 1 < width m) (hβ : 0 < β) (hH : Envelope H (log (width m)))
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q (log (width L)) (log (width m))) w)
    (hc : Depth.Common (Depth.visit ν S p Q (log (width L)) (log (width m))) w J)
    (hU : U ∈ 𝓝 Q)

include hν hS hp hm hβ hH hv hw hc hU

theorem visit (s : ℕ) :
    ∀ᶠ n in Depth.visit ν S p Q (log (width L)) (log (width m)),
      Depth.cell ν S p U (shift m L s) (log (width m)) n := by
  let l := Depth.visit ν S p Q (log (width L)) (log (width m))
  have hmove : Tendsto (fun n => n+s) l l := by
    apply hc.moves hw (L := s)
    filter_upwards [Magnetic.Word.Wall.depth_one hw hc] with n hn
    rw [show Nat.dist n (n+s) = s by unfold Nat.dist; omega]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hn
  have hℓ := Real.log_pos (Nat.one_lt_cast.mpr hm : 1 < (width m:ℝ))
  filter_upwards [hmove.eventually (Depth.visits hν hS hp hℓ hβ hH hv hU)] with n hn
  have ht : time (shift m L s) (log (width m)) n =
      time (log (width L)) (log (width m)) (n+s) := by
    unfold time shift
    push_cast
    ring
  unfold Depth.cell good
  rw [ht]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
