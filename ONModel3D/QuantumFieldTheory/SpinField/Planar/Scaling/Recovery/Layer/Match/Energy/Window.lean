module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Energy.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Energy.Average
import Mathlib.Tactic.Linarith

/-! A single translated energy window. The fourth and eighth
moments of its magnetic reading have the same uniform bounds after
cutting to a free box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Energy

open MeasureTheory StatisticalMechanics PhaseDiagram
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior covariant_reading)
open Stress.Fixed.Construction.Signal (variance variance_nonneg)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

def reading (o : Site) (l : ℕ) (w : Site → ℝ) (j : Fin 2) (σ : Ω) :=
  magnetic (box l) w j (shift o σ)

def bound (V : ℝ) := 1 + 6 * V^2

theorem bound_pos (V : ℝ) : 0 < bound V := by unfold bound; positivity

variable {ν μ π : State} {o : Site} {l : ℕ} {w : Site → ℝ} {V : ℝ}

theorem continuous_reading (o : Site) (l : ℕ) (w : Site → ℝ) (j : Fin 2) :
    Continuous (reading o l w j) :=
  ((VectorTest.magnetic (box l) w).continuous j).comp (continuous_shift o)

theorem reading_support (o : Site) (l : ℕ) (w : Site → ℝ) (j : Fin 2) :
    DependsOn (reading o l w j) (move o (box l) : Set Site) :=
  fun _ _ h => (VectorTest.magnetic _ w).support j fun i hi => h _ ((mem_move o i).mpr hi)

theorem reading_even (o : Site) (l : ℕ) (w : Site → ℝ) (j : Fin 2) :
    evenTest (fun σ => reading o l w j σ ^ 2) := by
  intro σ
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  change (field (box l) w (rotateConfig U (shift o σ)) j)^2 = _
  rw [covariant_field]
  exact neg_sq (reading o l w j σ)

theorem reading_size (hν : IsFreeBoundaryState betaChi ν)
    (hμ : FreeExterior μ (move o (box l))) (hπ : FreeExterior π (move o (box l)))
    (hw : variance ν (box l) w ≤ V) (j : Fin 2) :
    Size μ π (fun σ => reading o l w j σ ^ 2) (bound V) := by
  have ha := variance_nonneg hν (box l) w
  refine ⟨(bound_pos _).le,?_,?_⟩
  · simp only [reading,← pow_mul]
    refine (moment_shift hν hμ w j 2).trans ?_
    norm_num [Nat.factorial,bound]
    linarith only [pow_le_pow_left₀ ha hw 2,sq_nonneg V]
  · simp only [reading,← pow_mul]
    refine (moment_shift hν hπ w j 4).trans ?_
    norm_num [Nat.factorial,bound]
    linarith only [pow_le_pow_left₀ ha hw 4,sq_nonneg V,sq_nonneg (V^2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Energy
end
