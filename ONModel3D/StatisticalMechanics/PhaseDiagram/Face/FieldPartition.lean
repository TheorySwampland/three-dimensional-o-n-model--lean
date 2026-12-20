module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field

/-! The pressure comparison of continuity/periodic.md, lines 48–50.
A uniform change in the exponent changes the logarithm of the
partition function by at most the same amount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Face

open QuantumFieldTheory.SpinField.Critical.Activation

variable {N : ℕ+} {T : Type} [Fintype T]

theorem log_integral_exp_le {f g : PeriodicConfig N T → ℝ} {D : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ η, f η - g η ≤ D) :
    Real.log (∫ η, Real.exp (f η) ∂spinProduct N T) ≤
      D + Real.log (∫ η, Real.exp (g η) ∂spinProduct N T) := by
  have hi : Integrable (fun η => Real.exp (f η)) (spinProduct N T) :=
    hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun η => Real.exp (g η)) (spinProduct N T) :=
    hg.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle := integral_mono hi (hj.const_mul (Real.exp D)) (fun η => by
    rw [← Real.exp_add, Real.exp_le_exp]
    exact sub_le_iff_le_add.mp (h η))
  rw [integral_const_mul] at hle
  have he := Real.log_le_log (integral_exp_pos hi) hle
  rwa [Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hj).ne', Real.log_exp] at he

variable [AddCommGroup T]

def fieldExponent (β : ℝ) (q : Site →+ T) (e : Fin N) (h : ℝ) (η : PeriodicConfig N T) : ℝ :=
  h * total e η + β * torusEnergy q η

theorem continuous_fieldExponent (β : ℝ) (q : Site →+ T) (e : Fin N) (h : ℝ) :
    Continuous (fieldExponent β q e h) :=
  ((continuous_total e T).const_mul h).add ((continuous_torusEnergy N q).const_mul β)

def logPartition (β : ℝ) (q : Site →+ T) (e : Fin N) (h : ℝ) : ℝ :=
  Real.log (∫ η, Real.exp (fieldExponent β q e h η) ∂spinProduct N T)

theorem log_fieldFactor (β : ℝ) (q : Site →+ T) (e : Fin N) (h : ℝ) :
    Real.log (fieldFactor β q e h) = logPartition β q e h - logPartition β q e 0 := by
  have hi := (continuous_fieldExponent β q e h).rexp.integrable_of_hasCompactSupport
    (μ := spinProduct N T) (.of_compactSpace _)
  have he : fieldFactor β q e h =
      (∫ η, Real.exp (fieldExponent β q e h η) ∂spinProduct N T) / torusPartition N β q := by
    rw [fieldFactor,integral_torusLaw]
    simp only [fieldExponent,Real.exp_add,torusWeight]
  rw [he,Real.log_div (integral_exp_pos hi).ne' (torusPartition_pos N β q).ne']
  simp only [logPartition,fieldExponent,zero_mul,zero_add,torusPartition,torusWeight]

end Face

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
