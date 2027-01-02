module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Adjust
import Mathlib.Tactic.Abel

/-! Apply the time correction without changing the static far reply. The missing vacuum row is returned separately for the difference of the two swing evaluations. -/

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

def changeRow (T : F.Tables) : Col :=
  Boundary.correction (system s α T) (delay s α (Time.discount F δ) T (Boundary.phase s α u T))
    (Boundary.phase s α u T) (initial h s α u θ T)

def solved (T : F.Tables) : Col :=
  initial h s α u θ T + (changeRow h s α u θ T).comp (Boundary.phase s α u T)

variable {s α u θ}

theorem change_analytic (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (fun T => (output F).comp (changeRow h s α u θ T)) o :=
  Chart.analytic_comp (analyticAt_const (v := output F)) (Boundary.analytic_correction
    (system_analytic s α) (system_unit s α) (delay_analytic h data hα)
    (Boundary.phase_analytic s hα) (Boundary.phase_zero data hα)
    (initial_analytic h data hα hθ))

def response (data : s.PeriodData) (hα : α.val ≤ u.val) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    Flat (Time.discount F δ) s.motor.far :=
  Boundary.adjust (h.located s).remote h.unit.1 (change_analytic h data hα hθ)

theorem solved_near (data : s.PeriodData) (hα : α.val ≤ u.val) (θ : ℝ) :
    ∀ᶠ T in 𝓝 o, Boundary.twist (system s α T)
      (delay s α (Time.discount F δ) T (Boundary.phase s α u T)) (Boundary.phase s α u T)
      (solved h s α u θ T) = source h s α u θ T := by
  have hu : ∀ᶠ T in 𝓝 o, IsUnit (system s α T) :=
    (system_analytic s α).continuousAt (Units.isOpen.mem_nhds (system_unit s α))
  filter_upwards [hu,Boundary.corrected_near (system_analytic s α) (system_unit s α)
    (delay_analytic h data hα) (Boundary.phase_analytic s hα) (Boundary.phase_zero data hα)]
    with T ht he
  refine (he (initial h s α u θ T)).trans ?_
  ext1 x
  exact congrArg (fun A : (W₀) →L[ℝ] W₀ => A (source h s α u θ T x))
    (_root_.Ring.mul_inverse_cancel _ ht)

set_option maxHeartbeats 4200000 in
theorem response_value (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (ht : Time.discount F δ < θ) :
    ∀ᶠ T in 𝓝 o, value (response h data hα hθ) α θ (Boundary.phase s α u T) T +
      extra h s α u θ T = (output F).comp (solved h s α u θ T) := by
  have hm := (Boundary.phase_analytic s hα).continuousAt.tendsto
  rw [Boundary.phase_zero data hα] at hm
  filter_upwards [inverse_near s α,hm.eventually (recover_near _ hθ)] with T hi he
  have hr : value (h.located s).remote α θ (Boundary.phase s α u T) T =
      (output F).comp ((system s α T)⁻¹ʳ.comp (impulse h s α u θ T)) := by
    rw [old_reply h s]
    refine (value_reply (tail h s) s.twin (inverseSymbol s) rfl rfl rfl α T
      h.unit.1 ht he.1 he.2).trans ?_
    rw [hi]
    rfl
  rw [response,Boundary.adjust_value _ _ _ _ _ ht he.1 he.2,hr]
  ext1 x
  simp only [extra,solved,initial,source,ContinuousLinearMap.comp_apply,
    _root_.add_apply,map_add]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
