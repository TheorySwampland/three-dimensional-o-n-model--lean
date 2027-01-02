module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place

/-! Solve the delayed point equations on the measured sheet. Both color responses are stored in the original slots and have the prescribed undisplaced sum. -/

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


variable (h : Margin F δ) (s : F.Solvable ι N r o V) (α u : Wide) (θ : ℝ)

def initial (c : Fin 2) (T : F.Tables) : A₀ :=
  value (color (h.located s).close c) α θ (phase s α u T) T

def change (c : Fin 2) (T : F.Tables) : A₀ :=
  correction (point s α T) (delay s α (Time.discount F δ) T (phase s α u T))
    (phase s α u T) (initial h s α u θ c T)

def solution (c : Fin 2) (T : F.Tables) : A₀ :=
  initial h s α u θ c T + (change h s α u θ c T).comp (phase s α u T)

variable {s α u θ}

theorem initial_analytic (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (c : Fin 2) :
    AnalyticAt ℝ (initial h s α u θ c) o :=
  value_analytic (color (h.located s).close c) α hθ (phase_analytic s hα) (phase_zero data hα)

theorem change_analytic (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (c : Fin 2) :
    AnalyticAt ℝ (change h s α u θ c) o :=
  analytic_correction (point_analytic s α) (point_unit s α) (delay_analytic h data hα)
    (phase_analytic s hα) (phase_zero data hα) (initial_analytic h data hα hθ c)

def near (data : s.PeriodData) (hα : α.val ≤ u.val) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    Flat (Time.discount F δ) s.motor.near :=
  adjust_colors (h.located s).close h.unit.1 (change_analytic h data hα hθ)

theorem solved_near (data : s.PeriodData) (hα : α.val ≤ u.val) (θ : ℝ) :
    ∀ᶠ T in 𝓝 o, ∀ c, twist (point s α T)
      (delay s α (Time.discount F δ) T (phase s α u T)) (phase s α u T)
      (solution h s α u θ c T) = (point s α T).comp (initial h s α u θ c T) :=
  (corrected_near (point_analytic s α) (point_unit s α) (delay_analytic h data hα)
    (phase_analytic s hα) (phase_zero data hα)).mono
      fun T ht c => ht (initial h s α u θ c T)

theorem near_value (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (ht : Time.discount F δ < θ) :
    ∀ᶠ T in 𝓝 o, ∀ c, value (color (near h data hα hθ) c) α θ (phase s α u T) T =
      solution h s α u θ c T := by
  have hm := (phase_analytic s hα).continuousAt.tendsto
  rw [phase_zero data hα] at hm
  filter_upwards [hm.eventually (recover_near _ hθ)] with T he c
  exact adjust_colors_value (h.located s).close h.unit.1
    (change_analytic h data hα hθ) c T α ht he.1 he.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
