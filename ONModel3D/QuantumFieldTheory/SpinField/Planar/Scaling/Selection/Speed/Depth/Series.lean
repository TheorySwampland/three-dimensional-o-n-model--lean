module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Observation

/-! The fixed-component lattice series gives the same physical
speed envelope on every logarithmic mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Critical MeasureTheory NonGaussian
open Equator.Peak.Wall (Table Template)
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg vector)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {V : ℝ → Raw}
    {T : Template (signal V)} {α κ ξ t₀ K η ℓ : ℝ}

theorem series_envelope (h : Table V T α κ ξ t₀ K)
    (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3)
    (hj : ∀ s, T.X s = vector (spacing s) (V s) j)
    (hr : Summable (fun n : ℕ => Equator.Rigid.Special.raw ν V j n))
    (hη : 0 < η) (hℓ : 0 < ℓ) :
    Envelope (exponential (signal V) t₀ η) ℓ := by
  have hunit := (h.pair_iff hν hη j hj).mp hr
  have hs := hunit.summable_square 0 one_pos
  exact envelope_exponential hη.le (fun s _ => signal_nonneg V s) h.cap
    (by simpa only [time,one_mul,zero_add] using hs) hℓ

theorem step_square {H G : ℝ → ℝ} {β : ℝ}
    (hH : Envelope H ℓ) (hG : Bound H β G) (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β) :
    Summable (fun n => (G (time s₀ ℓ (n+1)) - G (time s₀ ℓ n)) ^ 2) := by
  obtain ⟨C,hC⟩ := hG.step s₀ hℓ hβ hH
  apply ((hH.summable_cost_sq s₀ hℓ hβ).mul_left (C^2)).of_norm_bounded_eventually_nat
  filter_upwards [hC] with n hn
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hn 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
