module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Cell

/-! The magnetic reference is the first colour of the same
window as used for calibration. Its ordinary squared norm is one
in the calibrated field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical QFTInfra.Foundation

def magnetic (ψ : RealTest) : Row where
  index := Unit
  color _ := 0
  test _ := ψ
  rule z := z ()
  continuous := continuous_apply _

theorem magnetic_apply (ψ : RealTest) (ω : Field 2) :
    (magnetic ψ).apply ω = ω (componentTest 0 ψ) := rfl

variable {μ : FieldLaw 2} {ψ : RealTest} {X Y : Row}

theorem magnetic_cell (h : Pack.Probe μ ψ) : (magnetic ψ).localCell :=
  ⟨fun _ => h.compact, fun _ => h.interior⟩

theorem magnetic_pair (h : Pack.Probe μ ψ) : Row.pair μ (magnetic ψ) (magnetic ψ) = 1 := by
  rw [Row.pair_self]
  exact h.normalized

theorem Row.localCell.join (hx : X.localCell) (hy : Y.localCell) (a b : ℝ) :
    (X.join Y a b).localCell := by
  constructor
  · rintro (i|j)
    · exact hx.1 i
    exact hy.1 j
  rintro (i|j)
  · exact hx.2 i
  exact hy.2 j

theorem Row.bounded.square (hx : X.bounded) (μ : FieldLaw 2) : X.square μ := by
  refine (integrable_const (μ := μ.toMeasure) (1 : ℝ)).mono'
    (X.continuous_apply.pow 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hx ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
