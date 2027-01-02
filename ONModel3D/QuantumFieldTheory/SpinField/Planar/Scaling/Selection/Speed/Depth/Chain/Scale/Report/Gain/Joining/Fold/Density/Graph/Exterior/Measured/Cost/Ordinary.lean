module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Obtain all coefficient and inverse estimates from the same measured word and its zero-step Gram matrix, uniformly over the enlarged time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Meet.Resolvent (Sequence)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {B : ℝ}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)

variable {k : ℕ} {ε m : ℝ}
    (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hF : F.Paid N F.bound)
    (ho : Tendsto (fun s => Selection.Path.origin (p s)) l (𝓝 (F.slice o u.width)))
    (hR : Meet.Trajectory.Growth l (fun s => Meet.Trajectory.layer (R s)))
    (hp : BoundedCoeff l p)
include H hw hJ hF ho hR hp

theorem ordinary (k : ℕ) (B : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 → ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      ∀ T : ℕ, (T:ℝ) ≤ B*window w s →
        Permit F (Read.word o u R p s n x a) T k (window w s) m (ε*window w s) := by
  have h : Shift.Gram.Ordinary l w o u R p k :=
    fun C _ he => uniform o u hw hJ hR hp k C he
  filter_upwards [Shift.Gram.estimated H u hw hJ hF ho h B one_pos,
    Shift.Gram.difference H u hw hJ hF ho h B (show 0 < 2*m by positivity) hε,
    series o u hw hJ hR hp hF k B one_pos] with s hd hi hc n hn x hx a ha T hT
  have h₁ := (hd n hn x hx a ha).2
  rw [one_mul] at h₁
  have h₂ := hc n hn x hx a ha
  refine ⟨h₁,fun M hM => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · have he := (hi n hn x hx a ha M hM).2
    rwa [show 2*m/2 = m by ring] at he
  · simpa only [Meet.Graph.Entries,one_mul,Nat.add_sub_cancel] using
      (h₂ (j+1) ((Nat.cast_le.mpr hj).trans hT)).1
  simpa only [one_mul] using (h₂ j ((Nat.cast_le.mpr hj.le).trans hT)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
