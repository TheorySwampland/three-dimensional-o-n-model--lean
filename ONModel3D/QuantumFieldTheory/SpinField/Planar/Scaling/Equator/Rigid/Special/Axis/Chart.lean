module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Physical
import Mathlib.Tactic.Ring

/-! The physical chart supplies both the smearing tests and the endpoint vectors for the common trial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Filter Set Strip MeasureTheory Projection.Axis
open scoped Real Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N : ℝ → Network E} {ξ : ℝ → E} {e L : ℝ}

theorem chart (h : ∀ᶠ a : ℝ in atTop, Chart (N a) ∧ Approximants (N a) (ξ a) (a+L) e) :
    UpperTest (deviation (Strip.reading (diamond N) ξ) e 1 L) ∧
      ∀ᶠ a : ℝ in atTop, ∀ d : ℝ, L < d → Endpoint (diamond N a d) (ξ a) := by
  constructor
  · apply upper_test zero_lt_one
    filter_upwards [h] with a ha
    obtain ⟨hc,y,r,hy,hz,hx,he⟩ := ha
    have hform : (fun u => Strip.reading (diamond N) ξ a (u-a)) = verticalForm (N a) (ξ a) := by
      funext u
      simp only [Strip.reading,diamond,verticalForm,Rigid.height,show a+(u-a)=u by ring]
    rw [hform]
    exact hc.physical hy hz hx he
  filter_upwards [h] with a ha
  obtain ⟨hc,y,r,_,hz,hx,he⟩ := ha
  intro d hd
  exact (hc.vertical_limit hz hx he (add_le_add_right hd.le a)).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
end
