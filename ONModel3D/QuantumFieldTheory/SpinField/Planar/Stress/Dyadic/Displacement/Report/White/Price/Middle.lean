module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Dual

/-!
# Control of the full white report by the two sparse endpoint experiments
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

namespace Experiment

variable (P : Experiment Ω I) {U : Ω → ℝ}

theorem central_drive : P.drive (Real.pi/4) = P.signal := by
  funext σ i
  rw [drive,midpoint,one_mul]
  rfl

theorem power_integrable (p t : ℝ) :
    Integrable (fun z => Gaussian.density P.prior.toMeasure (P.drive t) z ^ (p+1)) (law I) :=
  (P.power_tame (K := {t}) isCompact_singleton (p+1)).integrable (Set.mem_singleton _)

theorem value_eq (p t : ℝ) :
    P.value (p-1) 1 t =
      ∫ z, Gaussian.density P.prior.toMeasure (P.drive t) z ^ (p+1) ∂law I := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  change P.mass t z ^ (p-1) * P.mass t z ^ 2 = P.mass t z ^ (p+1)
  rw [show p+1 = p-1+((2:ℕ):ℝ) by push_cast; ring,
    Real.rpow_add (P.mass_pos t z), Real.rpow_natCast]

theorem moment [DecidableEq I] {n : ℕ} {C : ℝ} (hn : 0 < n) (hC : 0 ≤ C)
    (h₀ : Dominates P.prior.toMeasure (P.drive 0) n C)
    (h₁ : Dominates P.prior.toMeasure (P.drive (Real.pi/2)) n C) :
    Gaussian.Moment P.prior.toMeasure P.signal (excess n) (C+1) := by
  have he := excess_pos hn
  have hh := P.middle_le (show -1 ≤ excess n-1 by linarith)
  rw [P.value_eq,P.value_eq,P.value_eq,P.central_drive] at hh
  have hb (t : ℝ) (h : Dominates P.prior.toMeasure (P.drive t) n C) :=
    (h.moment (P.continuous_drive t).measurable hC hn (P.power_integrable _ _)).2
  have hi := P.power_integrable (excess n) (Real.pi/4)
  rw [P.central_drive] at hi
  exact ⟨hi, hh.trans (max_le (hb _ h₀) (hb _ h₁))⟩

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
