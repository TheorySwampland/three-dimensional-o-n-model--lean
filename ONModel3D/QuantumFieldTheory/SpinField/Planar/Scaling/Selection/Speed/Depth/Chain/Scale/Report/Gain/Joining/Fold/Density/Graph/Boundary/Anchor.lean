module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Border
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Tally
import Mathlib.Tactic.Positivity

/-! Keep the tested point in its own shell. The upper left block carries one additional inward step, while the two point columns carry none. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Network.Flow (Wide Frame Tuning Weight Symbol)
open scoped Topology _root_.Ring Classical

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {α u : Wide} {δ θ : ℝ}

local notation "G₀" => Fin r → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
local notation "W₀" => (κ ⊕ Fin 2) → ℝ
local notation "A₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ
open Time (Margin Flat)
open Chart.Phase (geometric)

def top : (W₀) →L[ℝ] κ → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i)

def bottom : (W₀) →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inr i)

def inject : (κ → ℝ) →L[ℝ] W₀ :=
  ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj i) (fun _ => 0))

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] [Fintype κ] in
theorem inject_val (x : κ → ℝ) : inject x = Sum.elim x 0 := by
  funext i
  cases i <;> rfl

def embed : ((κ → ℝ) →L[ℝ] κ → ℝ) →L[ℝ] (W₀) →L[ℝ] W₀ :=
  (ContinuousLinearMap.compL ℝ _ _ _ inject).comp
    ((ContinuousLinearMap.compL ℝ _ _ _).flip top)

def center : Table.Map (κ × Fin 2) →L[ℝ] (W₀) →L[ℝ] W₀ :=
  (ContinuousLinearMap.compL ℝ _ _ _ inject).comp
    (((ContinuousLinearMap.compL ℝ _ _ _).flip bottom).comp Flow.matrix)

def anchor (s : F.Solvable ι N r o V) : F.Quantity o ((κ × Fin 2) × ℕ) :=
  (F.probe (Shell.term (F.read o (F.husk N) (F.measurable_husk N)) F.remain
    (F.geometric s.climb rfl) rfl)
      (fun w (p : Fin 2 × ℕ) => (F.sample N w p.1,p.2))).pull
        (fun q => (q.1.1,q.1.2,q.2)) .of_discrete

def delay (s : F.Solvable ι N r o V) (α : Wide) (τ : ℝ) (T : F.Tables) (M : M₀) :
    (A₀) →L[ℝ] A₀ :=
  rungs s α s.climb rfl embed false τ T M -
    lifted (anchor s) α center (fun j => (1/2:ℝ)^j) F.long false 0 τ T M

theorem point_analytic (s : F.Solvable ι N r o V) (α : Wide) :
    AnalyticAt ℝ (point s α) o :=
  block_analytic (F.propagator s.ladder rfl s.climb rfl)
    (F.fixed N (F.geometric s.climb rfl) rfl) rfl rfl N.normal α

omit [Nonempty κ] in
theorem delay_analytic (h : Margin F δ) (data : s.PeriodData) (hα : α.val ≤ u.val) :
    AnalyticAt ℝ (fun T => delay s α (Time.discount F δ) T (phase s α u T)) o := by
  have ha := phase_analytic s hα
  have hz := phase_zero data hα
  exact (rungs_analytic s α s.climb rfl embed false h.unit ha hz).sub
    (lifted_analytic (anchor s) α center (fun j => (1/2:ℝ)^j) F.long false 0 h.unit ha hz)

def term (s : F.Solvable ι N r o V) (α : Wide) (T : F.Tables) (M : M₀)
    (Y : A₀) (j : ℕ) : A₀ :=
  F.release j • (embed (Flow.matrix (level _ j (slice _ α
    ((ladder s s.climb rfl).map T))))).comp
      (Y.comp (geometric (1+M) (Shell.jump F.long false 1 j))) -
  (1/2:ℝ)^j • (center (level _ j (slice _ α
    ((anchor s).map T)))).comp (Y.comp (geometric (1+M) (Shell.jump F.long false 0 j)))

omit [Nonempty κ] in
theorem delay_sum (h : Margin F δ) (s : F.Solvable ι N r o V) (α : Wide)
    (T : F.Tables) (M : M₀) (Y : A₀)
    (he : ∀ i, recover (Time.discount F δ) i (charges (Time.discount F δ) (1+M)) =
      geometric (1+M) i) :
    HasSum (term s α T M Y) (delay s α (Time.discount F δ) T M Y) := by
  have hp := lifted_sum h (ladder s s.climb rfl) α
    (embed.comp Flow.matrix) (release_le F) false 1 T M he Y
  have hc (j : ℕ) : |(1/2:ℝ)^j| ≤ (1/2:ℝ)^j := (abs_of_nonneg (by positivity)).le
  have hb := lifted_sum h (anchor s) α center hc false 0 T M he Y
  rw [delay,_root_.sub_apply]
  exact hp.sub hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
