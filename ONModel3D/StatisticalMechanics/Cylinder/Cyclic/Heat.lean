module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Skew
import Mathlib.Tactic

/-! The diagonal heat trace at positive integer time, with the transverse seam imposed by the skew period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open MeasureTheory Filter

variable {p : ℕ}

def heat (N L : ℕ+) (β : ℝ) (p : ℕ) : ℝ :=
  if h : 0 < p then
    letI : NeZero (2 * p) := ⟨by omega⟩
    ∫ σ : Fin (2 * p) × Square L → Spin N,
      Diagonal.skew L β p (fun j u => σ (j, u)) ∂Measure.pi (fun _ => sphereLaw N)
  else 0

theorem heat_eq (N L : ℕ+) (β : ℝ) (p : ℕ) [NeZero (2 * p)] :
    heat N L β p = ∫ σ : Fin (2 * p) × Square L → Spin N,
      Diagonal.skew L β p (fun j u => σ (j, u)) ∂Measure.pi (fun _ => sphereLaw N) := by
  have := NeZero.ne (2*p)
  rw [heat, dite_eq_left (by omega : 0 < p)]

theorem continuous_heat (N L : ℕ+) (β : ℝ) (p : ℕ) [NeZero (2 * p)] :
    Continuous (fun σ : Fin (2 * p) × Square L → Spin N =>
      Diagonal.skew L β p (fun j u => σ (j, u))) :=
  (Diagonal.continuous_skew N L β p).comp
    (continuous_pi fun j => continuous_pi fun u => continuous_apply (j, u))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
