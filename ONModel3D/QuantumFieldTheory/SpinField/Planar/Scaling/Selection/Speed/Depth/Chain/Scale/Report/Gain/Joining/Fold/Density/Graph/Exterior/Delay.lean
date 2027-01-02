module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Rungs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Tally
import Mathlib.Tactic.Positivity

/-! Twist the transposed bridge at the next sphere and the negative lower row at the present sphere. The extra period belongs only to the bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Network.Flow (Frame Wide Tuning Symbol Weight)
open Fold.Time (Margin Flat)
open scoped Classical Topology _root_.Ring

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {α u : Wide} {δ θ : ℝ}
local notation "W₀" => (κ ⊕ Fin 1) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "U₀" => Fin F.ends.count → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Boundary (rungs lifted ladder slice)
open Chart.Phase (geometric)
local notation "Col" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 1) → ℝ

def crest (F : Frame κ) (o : F.Tables) (i : Fin F.ends.count) :
    F.Quantity o (Flow.Hulled × ℕ) :=
  Shell.term (F.read o (F.crown i) (F.measurable_crown i)) Weight.one (F.flat o) rfl

def delay (s : F.Solvable ι N r o V) (α : Wide) (τ : ℝ) (T : F.Tables) (M : M₀) :
    (Col) →L[ℝ] Col :=
  rungs s α (F.flat o) rfl bridge true τ T M +
    ∑ i, lifted (crest F o i) α (empty F i) (fun j => (1/2:ℝ)^j) F.long true 0 τ T M

theorem delay_analytic (h : Margin F δ) {s : F.Solvable ι N r o V}
    (data : s.PeriodData) (hα : α.val ≤ u.val) :
    AnalyticAt ℝ (fun T => delay s α (Time.discount F δ) T (Boundary.phase s α u T)) o := by
  have ha := Boundary.phase_analytic s hα
  have hz := Boundary.phase_zero data hα
  exact (Boundary.rungs_analytic s α (F.flat o) rfl bridge true h.unit ha hz).add
    (Finset.analyticAt_fun_sum _ fun i _ =>
      Boundary.lifted_analytic (crest F o i) α (empty F i) (fun j => (1/2:ℝ)^j)
        F.long true 0 h.unit ha hz)

def term (s : F.Solvable ι N r o V) (α : Wide) (T : F.Tables) (M : M₀)
    (Y : Col) (j : ℕ) : Col :=
  F.release j • (bridge (Flow.matrix (Boundary.level _ j (slice _ α
    ((ladder s (F.flat o) rfl).map T))))).comp
      (Y.comp (geometric (1+M) (Shell.jump F.long true 1 j))) +
  ∑ i, (1/2:ℝ)^j • (empty F i (Boundary.level _ j (slice _ α
    ((crest F o i).map T)))).comp (Y.comp (geometric (1+M) (Shell.jump F.long true 0 j)))

set_option maxHeartbeats 4800000 in
theorem delay_sum (h : Margin F δ) (s : F.Solvable ι N r o V) (α : Wide)
    (T : F.Tables) (M : M₀) (Y : Col)
    (he : ∀ i, recover (Time.discount F δ) i (charges (Time.discount F δ) (1+M)) =
      geometric (1+M) i) :
    HasSum (term s α T M Y) (delay s α (Time.discount F δ) T M Y) := by
  have hp := Boundary.lifted_sum h (ladder s (F.flat o) rfl) α
    (bridge.comp Flow.matrix) (Boundary.release_le F) true 1 T M he Y
  have hc (j : ℕ) : |(1/2:ℝ)^j| ≤ (1/2:ℝ)^j := (abs_of_nonneg (by positivity)).le
  have hb := hasSum_sum (s := Finset.univ) fun i _ =>
    Boundary.lifted_sum h (crest F o i) α (empty F i) hc true 0 T M he Y
  rw [delay,_root_.add_apply,_root_.sum_apply]
  exact hp.add hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
