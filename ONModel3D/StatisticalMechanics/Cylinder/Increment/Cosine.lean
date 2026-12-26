module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Fejer

/-! Linear evaluation of a finite cosine series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

def form (r : ℕ → ℝ) := Finsupp.linearCombination ℝ r

theorem form_eq (r : ℕ → ℝ) (a : ℕ →₀ ℝ) :
    form r a = ∑ i ∈ a.support, a i * r i := by
  rw [form,Finsupp.linearCombination_apply]
  rfl

theorem form_single (r : ℕ → ℝ) (i : ℕ) (c : ℝ) :
    form r (Finsupp.single i c) = c * r i := by
  simp [form]

theorem wave_eq (a : ℕ →₀ ℝ) (θ : ℝ) :
    wave a θ = form (fun i => Real.cos (i * θ)) a := rfl

theorem read_eq (N L : ℕ+) (β : ℝ) (x : Square L) (a : ℕ →₀ ℝ) :
    read N L β x a = form (corr N L β x) a := rfl

theorem continuous_wave (a : ℕ →₀ ℝ) : Continuous (wave a) := by
  simp only [funext (wave_eq a),form_eq]
  fun_prop

theorem cos_product (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x+y) + Real.cos (x-y)) / 2 := by
  rw [Real.cos_add,Real.cos_sub]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
