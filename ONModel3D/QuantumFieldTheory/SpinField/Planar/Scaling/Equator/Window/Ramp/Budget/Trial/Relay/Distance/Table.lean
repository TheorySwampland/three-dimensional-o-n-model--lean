module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Weight

/-! Translation smoothing on the real conditional table. Every
integral uses one common pattern law and the same exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}

/-- Read all patterns in the original coordinates, leaving the exterior fixed. -/
def table (ν : State) (r d : ℕ) (o x : Site) :
    SpinConfiguration 2 × Pattern 2 (box r) → ℝ :=
  (moving ν (move o (box d)) r (o + x)).uncurry

theorem continuous_table (ν : State) (r d : ℕ) (o x : Site) :
    Continuous (table ν r d o x) := joint_moving _ _ _ _

theorem table_pos (ν : State) (r d : ℕ) (o x : Site) (a : SpinConfiguration 2 × Pattern 2 (box r)) :
    0 < table ν r d o x a := moving_pos _ _ _ _ _ _

def smooth (ν : State) (r d : ℕ) (o : Site) (b s : ℕ)
    (a : SpinConfiguration 2 × Pattern 2 (box r)) :=
  K b s fun x => table ν r d o x a

theorem continuous_smooth (ν : State) (r d : ℕ) (o : Site) (b s : ℕ) :
    Continuous (smooth ν r d o b s) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_table _ _ _ _ _)

theorem first_smooth (ν : State) (r d : ℕ) (o : Site) (hb : 1 ≤ b)
    (a : SpinConfiguration 2 × Pattern 2 (box r)) :
    smooth ν r d o b 1 a = table ν r d o 0 a :=
  Smoothing.unit hb _

def detail (ν : State) (r d : ℕ) (o : Site) (b s t : ℕ)
    (σ : SpinConfiguration 2) : ℝ :=
  ∫ y, |smooth ν r d o b s (σ,y) - smooth ν r d o b t (σ,y)| ∂base ν (box r)

theorem detail_nonneg (ν : State) (r d : ℕ) (o : Site) (b s t : ℕ) (σ : SpinConfiguration 2) :
    0 ≤ detail ν r d o b s t σ := integral_nonneg fun _ => abs_nonneg _

theorem continuous_detail (ν : State) (r d : ℕ) (o : Site) (b s t : ℕ) :
    Continuous (detail ν r d o b s t) := by
  let f (σ : SpinConfiguration 2) (y : Pattern 2 (box r)) :=
    |smooth ν r d o b s (σ,y) - smooth ν r d o b t (σ,y)|
  have hc : Continuous f.uncurry :=
    ((continuous_smooth ν r d o b s).sub (continuous_smooth ν r d o b t)).abs
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := base ν (box r)) hc isCompact_univ

theorem integral_detail (μ ν : State) (r d : ℕ) (o : Site) (b s t : ℕ) :
    (∫ σ, detail ν r d o b s t σ ∂μ.toMeasure) =
      ∫ a, |smooth ν r d o b s a - smooth ν r d o b t a|
        ∂μ.toMeasure.prod (base ν (box r)) := by
  have hc : Continuous fun a => |smooth ν r d o b s a - smooth ν r d o b t a| :=
    ((continuous_smooth _ _ _ _ _ _).sub (continuous_smooth _ _ _ _ _ _)).abs
  exact (integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
