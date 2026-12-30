module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Adjoin
public import UniqueCFT.Entropy.Pressure.Approximation.Bounds
public import UniqueCFT.Entropy.Pulse.Cap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain

/-! Relative entropy on a relative commutant with a finite matrix
cut approaches its value on the full relative commutant. No nesting
between the internal matrix approximants is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.Kosaki (integrand envelope integrableOn_envelope integrand_le_envelope)
open scoped Topology

variable {A t : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Pressure.Approximation
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x Ω : H}
    {S : ℕ → VonNeumannAlgebra H}

open Corner.Linear (Recovers cost FiniteAt)
local notation "V" => UniqueCFT.Entropy.Pressure.Approximation.value

open Corner.Mix (Admissible)
open Read.Mix (direction norm_direction)
variable {P Q : VonNeumannAlgebra H}

theorem cost_from_above (hl : ∀ n, M ≤ S n) (hu : ∀ n, S n ≤ Q)
    (h : Recovers (fun n => (S n).commutant) M.commutant Ω x)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hi : FiniteAt Q x Ω) :
    Tendsto (fun n => cost (S n) x Ω) atTop (𝓝 (cost M x Ω)) := by
  apply tendsto_integral_of_dominated_convergence
    (F := fun n => integrand (V (S n) Ω x)) (f := integrand (V M Ω x))
    (integrand (V Q Ω x)) _ hi
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (integrand_nonneg _ hΩ hx ht)]
    exact sub_le_sub_right (Level.Relative.score_mono (hu n) x Ω ht) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (score_from_above hl h ht).sub_const _
  · exact fun n => (integrand_continuousOn (S n) Ω x).aestronglyMeasurable measurableSet_Ioi

theorem truncate_tendsto [TopologicalSpace.SeparableSpace H] (h : Matrices atTop S P)
    (hΩ : ‖Ω‖ = 1) (hx : Admissible Q x Ω) :
    Tendsto (fun n => Corner.Mix.reading (truncateRail Q (S n)) x Ω) atTop
      (𝓝 (Corner.Mix.reading (truncateRail Q P) x Ω)) := by
  by_cases hz : x = 0
  · simp only [hz,Corner.Mix.reading_zero]
    exact tendsto_const_nhds
  have hl (n : ℕ) : truncateRail Q P ≤ truncateRail Q (S n) :=
    le_meet.mpr ⟨truncateRail_le ..,((le_meet.mp (le_refl (truncateRail Q P))).2.trans
      (anti (h.subset n)))⟩
  have hh : Recovers (fun n => (truncateRail Q (S n)).commutant)
      (truncateRail Q P).commutant Ω (direction x) := by
    simp only [truncateRail_eq,VonNeumannAlgebra.commutant_commutant]
    exact Form.recover_join h Q.commutant _ _
  exact (cost_from_above hl (fun _ => truncateRail_le ..) hh hΩ (norm_direction hz)
    (hx.finite hz)).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual
