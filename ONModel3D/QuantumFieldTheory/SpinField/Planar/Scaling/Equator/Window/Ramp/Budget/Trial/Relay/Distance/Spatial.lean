module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Definition

/-! The exact spin window satisfies the spatial recursion. Only
the single-position first moment remains as input. -/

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

variable {n r m : ℕ} {o x y : Site} {s : ℕ → ℝ} {K : ℝ}

def field (i : Distance) (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) :
    Spatial.Reading :=
  fun n o x => i.score betaChi ν (move o (box (2 * n))) (move x (box r))

theorem inner (hn : 2 * r ≤ n) (hx : x ∈ move o (box n)) :
    move x (box r) ⊆ move o (box (2 * n)) :=
  Prediction.move_inside (by have := Prediction.gap_le.mpr hx; omega)

/-- The only probabilistic input for spatial averaging is a first
moment on a free cube, with its distance centered at the full state. -/
def FirstMoment (i : Distance) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (s : ℕ → ℝ) (K : ℝ) (r : ℕ) :=
  ∀ {n o x}, 2 * r ≤ n → x ∈ move o (box n) →
    (∫ σ, i.field ν r n o x σ ∂(Spatial.reference n o).toMeasure) ≤ K * s n / s r

theorem control (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (h : i.FirstMoment ν s K r) : Spatial.Control s K r (i.field ν r) where
  continuous _ _ := i.continuous_score _ _ _ _
  nonneg _ _ := i.score_nonneg _ _ _ _
  upper hn hx := i.score_upper (inRegion_of_gibbs (free_isGibbs hν) _ _ le_rfl).window (inner hn hx)
  locality hn hx := by
    intro σ τ he
    exact i.score_boundary _ _ (inner hn hx) (fun j hj =>
      he j (Prediction.surround _ _ (Finset.mem_sdiff.mp hj).1))
  first := h
  compare _ _ _ hy _ _ σ := i.score_compare (Invariant.full hν _)
    ((Prediction.move_inside (by rw [Prediction.gap_self, zero_add]; exact Nat.le_succ _)).trans hy) σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
