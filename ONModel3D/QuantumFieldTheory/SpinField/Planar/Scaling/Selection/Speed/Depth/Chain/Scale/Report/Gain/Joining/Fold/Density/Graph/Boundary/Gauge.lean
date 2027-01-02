module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Balance

/-! The comparison of point units uses one-period differences. Divide the measured change over a long step by its actual mean before taking the shorter comparison. -/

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

variable (h : Margin F δ)

theorem slow_analytic (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (c : Fin 2) :
    AnalyticAt ℝ (fun T => balance θ F.long
      (value (color (near h data hα hθ) c) α θ (phase s α u T) T) (phase s α u T)) o :=
  balance_analytic hθ F.long (phase_analytic s hα) (phase_zero data hα)
    (value_analytic (color (near h data hα hθ) c) α hθ (phase_analytic s hα) (phase_zero data hα))

def slow (data : s.PeriodData) (hα : α.val ≤ u.val) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    Flat (Time.discount F δ) s.motor.near :=
  adjust_colors (near h data hα hθ) h.unit.1 (slow_analytic h data hα hθ)

theorem slow_value (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (ht : Time.discount F δ < θ) :
    ∀ᶠ T in 𝓝 o, ∀ c,
      let B := phase s α u T
      let H := (F.long:ℝ)⁻¹ • ∑ i ∈ Finset.range F.long, Chart.Phase.along (1+B) (-(i:ℤ))
      (value (color (slow h data hα hθ) c) α θ B T).comp H = solution h s α u θ c T := by
  have hm := (phase_analytic s hα).continuousAt.tendsto
  have hz := phase_zero data hα
  have hu : IsUnit (mean θ F.long (phase s α u o)) := by
    rw [hz,mean_zero]
    exact isUnit_one
  rw [hz] at hm
  filter_upwards [hm.eventually (recover_near _ hθ),
    unit_near (mean_analytic hθ F.long (phase_analytic s hα) hz) hu,
    near_value h data hα hθ ht] with T he hT hx c
  dsimp only
  rw [← mean_eq F.long_pos he.1 he.2,slow,
    adjust_colors_value _ _ _ _ _ _ ht he.1 he.2,balance_mul hT,hx]
  ext1 x
  exact congrArg (fun C : M₀ => solution h s α u θ c T (C x))
    (_root_.Ring.inverse_mul_cancel _ hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
