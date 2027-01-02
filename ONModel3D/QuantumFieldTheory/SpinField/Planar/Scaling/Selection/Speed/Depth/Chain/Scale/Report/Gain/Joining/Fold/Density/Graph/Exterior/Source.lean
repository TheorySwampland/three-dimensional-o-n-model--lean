module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Phase

/-! Form the transposed exterior source on the common measured sheet. Its lower entry is minus the true vacuum exterior, including the shell of index zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Network.Flow (Frame Wide Tuning Symbol Weight)
open Fold.Time (Margin Flat)
open scoped Classical Topology _root_.Ring

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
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

open Boundary (value)
variable (h : Margin F δ) (s : F.Solvable ι N r o V) (α u : Wide) (θ : ℝ)
local notation "Col" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 1) → ℝ

def impulse (T : F.Tables) : Col :=
  inject.comp ((transpose (sampled s.twin α T)).comp ((entrance F).comp
    (value (tail h s) α θ (Boundary.phase s α u T) T)))

def absence (T : F.Tables) : Col :=
  vacuum.comp (-value (bare h s) α θ (Boundary.phase s α u T) T)

def source (T : F.Tables) : Col := impulse h s α u θ T + absence h s α u θ T

def initial (T : F.Tables) : Col :=
  (system s α T)⁻¹ʳ.comp (source h s α u θ T)

def extra (T : F.Tables) : (G₀) →L[ℝ] U₀ :=
  (output F).comp ((system s α T)⁻¹ʳ.comp (absence h s α u θ T))

variable {s α u θ}

theorem impulse_analytic (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (impulse h s α u θ) o := by
  have ht := Boundary.value_analytic (tail h s) α hθ
    (Boundary.phase_analytic s hα) (Boundary.phase_zero data hα)
  have hd := (transpose (κ := κ) (ι := κ)).analyticAt (sampled s.twin α o)
  exact Chart.analytic_comp (analyticAt_const (v := inject (κ := κ)))
    (Chart.analytic_comp (hd.comp (sampled_analytic s.twin α))
      (Chart.analytic_comp (analyticAt_const (v := entrance F)) ht))

theorem absence_analytic (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (absence h s α u θ) o :=
  Chart.analytic_comp (analyticAt_const (v := vacuum (κ := κ)))
    (Boundary.value_analytic (bare h s) α hθ
      (Boundary.phase_analytic s hα) (Boundary.phase_zero data hα)).neg

theorem initial_analytic (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (initial h s α u θ) o :=
  Chart.analytic_comp (Boundary.analytic_inverse (system_analytic s α) (system_unit s α))
    ((impulse_analytic h data hα hθ).add (absence_analytic h data hα hθ))

theorem extra_analytic (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (extra h s α u θ) o :=
  Chart.analytic_comp (analyticAt_const (v := output F))
    (Chart.analytic_comp (Boundary.analytic_inverse (system_analytic s α) (system_unit s α))
      (absence_analytic h data hα hθ))

theorem extra_entry (s : F.Solvable ι N r o V) (α u : Wide) (θ : ℝ) :
    ∀ᶠ T in 𝓝 o, ∀ x : G₀, ∀ i, extra h s α u θ T x i =
      ∑ j, F.ends.left j i * ((inverseSymbol s).map T (α,.inr 0,.inl j) *
        (-value (bare h s) α θ (Boundary.phase s α u T) T x 0)) := by
  filter_upwards [inverse_near s α] with T ht x i
  rw [extra,ContinuousLinearMap.comp_apply,output_val,← ht,
    ContinuousLinearMap.comp_apply,absence,ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bottom_entry,transpose_entry,sampled_entry]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
