module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.Chart

/-! Interior moments of an ordered sequence of physical lines after
removing the field. The starting vertex is arbitrary and the observation
block may be any smaller block inside the terminal chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum

open MeasureTheory NonGaussian Bridge Relative
open Relative.Weak (State)
open StatisticalMechanics.Susceptibility.Average Trail Component
open Twist.Row

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

theorem blocks (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hh : ρ < 3) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
        (R : Rotor V E) (P : Site → V) {o : Site} {s : ℕ}, s ≤ N →
        Retain.Weak.Interior ν (State.ofGraph R.base 1 P) (block o s) δ →
        ∀ {o' j}, block o' j ⊆ block o s → ∀ (x : V) (z : Site), z ∈ block o s → ∀ k ≤ m,
        (∑ a : Fin k → ↥(block o' j),
          between (erase R) x (List.ofFn fun i => P (a i)) (P z)
            (partition (erase R)) full / (erase R).Z 1) ≤ C * duration ν ρ j ^ k *
          (Bridge.response R.base 1 x (P z) + ((block o' j).card : ℝ)⁻¹ *
            ∑ i ∈ block o' j, Bridge.response R.base 1 x (P i)) := by
  obtain ⟨C,hC,h⟩ := chart hν hρ hh m
  refine ⟨C,hC,fun N => ?_⟩
  obtain ⟨δ,hδ,hb⟩ := h N
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ R P o s hs ha o' j hj x z hz k hk
  exact (between_power R P _ x (P z) k).trans
    (hb R.base P hs ha zero_le_one le_rfl (fun _ _ => rfl) hj x z hz k hk)

theorem moments (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hh : ρ < 3) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
        (R : Rotor V E) (P : Site → V) {o : Site} {s : ℕ}, s ≤ N →
        Retain.Weak.Interior ν (State.ofGraph R.base 1 P) (block o s) δ →
        ∀ (y z : Site), z ∈ block o s → ∀ k ≤ m,
        (∑ a : Fin k → ↥(block o s),
          between (erase R) (P y) (List.ofFn fun i => P (a i)) (P z)
            (partition (erase R)) full / (erase R).Z 1) ≤ C * duration ν ρ s ^ k *
          ((State.ofGraph R.base 1 P).pair y z + ((block o s).card : ℝ)⁻¹ *
            ∑ x ∈ block o s, (State.ofGraph R.base 1 P).pair y x) := by
  obtain ⟨C,hC,h⟩ := blocks hν hρ hh m
  refine ⟨C,hC,fun N => ?_⟩
  obtain ⟨δ,hδ,hb⟩ := h N
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ R P o s hs ha y z hz k hk
  have hp (u : Site) : Bridge.response R.base 1 (P y) (P u) = (State.ofGraph R.base 1 P).pair y u := by
    rw [Bridge.response_one]
    simp only [State.pair,State.ofGraph,map_div,Arm.relabel_evaluation,Graph.weaken_one]
  simpa only [hp] using hb R P hs ha (Finset.Subset.refl _) (P y) z hz k hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
