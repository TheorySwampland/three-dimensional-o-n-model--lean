module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charged
import Mathlib.Tactic.Positivity

/-! Operate on the whole pair of signed histories. Keep the template and point sums separate, since they use different first delays and different measured coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network Resolve
open Network.Flow (Frame Wide Tuning)
open Boundary (level slice ladder anchor embed center inject top bottom)
open Exterior (roll charged sync unweight)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {γ : ℝ} (s : F.Solvable ι N r o V) (u : Wide)

local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "D₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ
variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "U₀" => Both (X →L[ℝ] (κ ⊕ Fin 2) → ℝ)

def template (γ : ℝ) (T : F.Tables) : (U₀) →L[ℝ] U₀ :=
  charged X γ false F.long 1 (Boundary.embed.comp Flow.matrix) F.release
    (Boundary.slice _ u ((Boundary.ladder s s.climb rfl).map T))

def colors (γ : ℝ) (T : F.Tables) : (U₀) →L[ℝ] U₀ :=
  charged X γ false F.long 0 Boundary.center (fun j => (1/2:ℝ)^j)
    (Boundary.slice _ u ((Boundary.anchor s).map T))

def equation (γ : ℝ) (T : F.Tables) : (U₀) →L[ℝ] U₀ :=
  roll X γ 0 (Flow.borderBase N.normal) - template s u X γ T + colors s u X γ T

theorem template_analytic (γ : ℝ) : AnalyticAt ℝ (template s u X γ) o := by
  have he := Fold.compose_layer (Boundary.ladder s s.climb rfl).analytic (Boundary.slice _ u)
  exact Fold.compose_layer (U' := (U₀) →L[ℝ] U₀) he
    (charged X γ false F.long 1 (Boundary.embed.comp Flow.matrix) F.release)

theorem colors_analytic (γ : ℝ) : AnalyticAt ℝ (colors s u X γ) o := by
  have he := Fold.compose_layer (Boundary.anchor s).analytic (Boundary.slice _ u)
  exact Fold.compose_layer (U' := (U₀) →L[ℝ] U₀) he
    (charged X γ false F.long 0 Boundary.center (fun j => (1/2:ℝ)^j))

theorem equation_analytic (γ : ℝ) : AnalyticAt ℝ (equation s u X γ) o :=
  (analyticAt_const.sub (template_analytic s u X γ)).add (colors_analytic s u X γ)

theorem half_le (j : ℕ) : |(1/2:ℝ)^j| ≤ (1/2:ℝ)^j :=
  (abs_of_nonneg (by positivity)).le

theorem equation_sync (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < γ^F.long)
    (T : F.Tables) : (equation s u X γ T).comp sync = equation s u X γ T := by
  refine ContinuousLinearMap.ext fun Y => ?_
  rw [ContinuousLinearMap.comp_apply,equation,_root_.add_apply,_root_.sub_apply,
    _root_.add_apply,_root_.sub_apply,template,colors,Exterior.roll_sync hγ,
    Exterior.charged_sync hγ hk false 1 _ (Boundary.release_le F),
    Exterior.charged_sync hγ hk false 0 _ half_le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
