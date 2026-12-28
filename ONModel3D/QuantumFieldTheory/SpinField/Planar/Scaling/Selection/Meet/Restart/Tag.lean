module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! One fixed finite analytic reporting rule, with a genuine sine
reading for each color. The rule and the comparison tolerance are
chosen before the extra magnetic window and its frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference Critical NonGaussian Threshold MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Equator.Window
open Recovery.Letter
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A] {ε d : ℝ}
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} (h : Tag.Fits ν ε f R e d) (ψ : RealTest) (t : ℝ)

def reader : Reader (A × Tag.Bits) :=
  Vector.reader (Tag.tests ψ f) (Tag.channel e R t)
    (Tag.channel_continuous e R t h.continuous)

theorem regular : Regular (reader h ψ t) := Vector.regular _ _ _

theorem mark (ω : Field 2) (j : Fin 2) :
    ((reader h ψ t).law ω).mean (Tag.mark j) =
      e.val * Real.sin (t * ω (componentTest (N := 2) j ψ)) :=
  Tag.channel_mean e R t _ j

theorem lower :
    ∃ a : ℝ, 0 < a ∧ ∀ ω w, a ≤ ((reader h ψ t).law ω).mass w := by
  obtain ⟨a,ha,hu⟩ := Tag.channel_lower e R t
  exact ⟨a,ha,fun _ w => hu _ w⟩

variable {ψ} (hψ : ∀ x, 1/2 < ‖x‖ → ψ x = 0)

include hψ in
theorem tight : Tight (reader h ψ t) :=
  Vector.tight _ _ _ (Tag.tests_zero hψ h.zero)

variable [MeasurableSingletonClass A]

theorem stable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    Stable hν hS (tight h t hψ) d ε := by
  filter_upwards [h.passes hS ψ t] with L hl j hj Q hQ
  refine hl j hj _ Q ?_ hQ
  intro σ i
  refine (Vector.sensor_read (Tag.tests ψ f) (Tag.channel e R t)
    (Tag.channel_continuous e R t h.continuous) (Tag.tests_zero hψ h.zero)
    hS (boxUnit hν) L σ i).trans ?_
  rw [box_factor]
  rfl

theorem select (hν : IsFreeBoundaryState betaChi ν) (hA : Ramp.Shell.Average ν)
    (hε : 0 < ε) :
    ∃ (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (d : ℝ),
      Tag.Fits ν ε f R e d := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  refine Tag.select hν Current.bounded_twist hη (inv_pos.mpr hc) ?_ hA hε
  rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
  exact hg.regular hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
