module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Turn

/-! A finite annular decision can be made invariant by taking the
maximum of the four rotated decisions. Its vacuum cost grows by at
most a factor of four, with no loss in the charged success probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open scoped Classical Topology
open Mixing (turn average turn_four)
open Wall (Observable vacuum)
open Wall.Separation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {t : ℝ}

def larger {I : Type*} (F G : Decision I) : Decision I where
  count := F.count + G.count
  label := Fin.append F.label G.label
  score := ⟨fun z => max (F.score (z ∘ Fin.castAdd G.count))
    (G.score (z ∘ Fin.natAdd F.count)),
    (F.score.continuous.comp (continuous_pi fun _ => continuous_apply _)).max
      (G.score.continuous.comp (continuous_pi fun _ => continuous_apply _))⟩
  range _ := ⟨(F.range _).1.trans (le_max_left ..),max_le (F.range _).2 (G.range _).2⟩

theorem larger_read {I : Type*} (F G : Decision I) (z : I → ℝ) :
    (larger F G).read z = max (F.read z) (G.read z) := by
  change max (F.score (Wall.Separation.select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count))
    (G.score (Wall.Separation.select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count)) = _
  exact congrArg₂ max (congrArg F.score (funext fun _ => by simp [Wall.Separation.select]))
    (congrArg G.score (funext fun _ => by simp [Wall.Separation.select]))

def maximum (F : Decision (Annulus t)) : Decision (Annulus t) :=
  let G := larger F (turn_score F)
  larger G (turn_score (turn_score G))

variable (h : Realizes ν S p u Q) (hS : IsRawField S) (F : Decision (Annulus t)) (n : ℕ)

theorem larger_lattice (G : Decision (Annulus t)) (σ : SpinConfiguration 2) :
    (larger F G).lattice h n σ = max (F.lattice h n σ) (G.lattice h n σ) :=
  larger_read _ _ _

include hS

theorem maximum_lattice (σ : SpinConfiguration 2) :
    (maximum F).lattice h n σ = max
      (max (F.lattice h n σ) (F.lattice h n (turn σ)))
      (max (F.lattice h n (turn (turn σ))) (F.lattice h n (turn (turn (turn σ))))) := by
  simp only [maximum,larger_lattice,lattice_turn h hS]

theorem maximum_turn (σ : SpinConfiguration 2) :
    (maximum F).lattice h n (turn σ) = (maximum F).lattice h n σ := by
  rw [maximum_lattice h hS,maximum_lattice h hS,turn_four]
  ac_rfl

theorem maximum_le (σ : SpinConfiguration 2) :
    F.lattice h n σ ≤ (maximum F).lattice h n σ := by
  rw [maximum_lattice h hS]
  exact (le_max_left ..).trans (le_max_left ..)

theorem maximum_cost : (∫ σ, (maximum F).lattice h n σ ∂vacuum) ≤
    4 * ∫ σ, F.lattice h n σ ∂vacuum := by
  let X : Observable := ⟨F.lattice h n,F.continuous_lattice h hS n⟩
  let Y : Observable := ⟨(maximum F).lattice h n,(maximum F).continuous_lattice h hS n⟩
  change (∫ σ, Y σ ∂vacuum) ≤ 4 * ∫ σ, X σ ∂vacuum
  rw [← mean X,← integral_const_mul]
  refine integral_mono (Wall.integrable Y) ((Wall.integrable _).const_mul _) fun σ => ?_
  change (maximum F).lattice h n σ ≤ 4 * average X σ
  rw [maximum_lattice h hS,← Mixing.orbit_eq,Mixing.orbit_apply]
  change max (max (X σ) (X (turn σ))) (max (X (turn (turn σ))) (X (turn (turn (turn σ))))) ≤ _
  have h₀ (ω) : 0 ≤ X ω := (F.lattice_bound h n ω).1
  simp only [max_le_iff]
  constructor <;> constructor <;> linarith only [h₀ σ,h₀ (turn σ),h₀ (turn (turn σ)),
    h₀ (turn (turn (turn σ)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
