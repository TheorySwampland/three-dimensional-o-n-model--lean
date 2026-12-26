module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Read
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Result

/-! The entire mesh and each snapshot have the same normalizing constant as the original spin graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

def mass := mean G.H (original G t)

theorem continuous_original : Continuous (original G t) :=
  Large.Plane.continuous_localRatio t

theorem original_ge (σ : V → Spin N) : 1 ≤ original G t σ :=
  Large.Plane.one_le_localRatio (fun _ => G.pos.le) (fun _ => le_rfl) t σ

theorem mass_ge : 1 ≤ mass G t :=
  (LayerBridge.Capacity.mean_const G.continuous_H 1).symm.trans_le
    (LayerBridge.Capacity.mean_mono G.continuous_H continuous_const (continuous_original G t)
      (original_ge G t))

theorem mass_pos : 0 < mass G t := zero_lt_one.trans_le (mass_ge G t)

theorem log_mass : Real.log (mass G t) = gain G t :=
  (Moderate.Exchange.gain_eq G.axes.ab (fun _ => G.pos.le) t).symm

theorem exp_gain : Real.exp (gain G t) = mass G t := by
  rw [← log_mass,Real.exp_log (mass_pos G t)]

theorem gain_nonneg : 0 ≤ gain G t := (log_mass G t) ▸ Real.log_nonneg (mass_ge G t)

theorem integral_bias :
    (∫ σ, bias G t σ ∂Record.law G.H) = (mass G t : ℂ) := by
  simpa only [Complex.ofReal_one, mul_one, mass, original] using
    lattice G t (F := fun _ => 1) continuous_const (fun _ _ => rfl)

theorem weighted_partition :
    (∫ σ, bias G t σ * (Real.exp (G.H σ) : ℂ) ∂prior V N) =
      ((partition G.H * mass G t : ℝ) : ℂ) := by
  have h := integral_bias G t
  rw [integral_tilt, div_eq_iff (Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos G.continuous_H).ne')] at h
  rw [h,mul_comm,Complex.ofReal_mul]

variable {t}

theorem integral_weight (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    (∫ ω, weight G t Δ ω ∂G.law m Δ) = mass G t := by
  simpa only [mul_one,mass] using path G t hΔ (Endpoint.integrable_boost G ht hΔ hb)
    (F := fun _ => 1) continuous_const (fun _ _ => rfl) (fun _ _ => rfl)

theorem integral_scene (ht : ∀ e, |t e| ≤ 1) (hs : 0 < s)
    (hb : Endpoint.cost 1 * s ≤ 1/(16*G.β)) :
    (∫ x, Real.exp (G.gain t s x) ∂G.snap s) = mass G t := by
  simpa only [mul_one,mass] using scene G t hs (Endpoint.integrable_sceneBoost G ht hs hb)
    (F := fun _ => 1) continuous_const (fun _ _ => rfl) (fun _ _ => rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
