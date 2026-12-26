module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State.Bound

/-! The common ultrafilter limit of all the cell masses. The prescribed Newton
edge bound is needed only off the diagonals, whereas convergence is also used for
touching cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State

open Finset MeasureTheory Filter
open Fat
open Mark (Converges Masses)
open Duration (cellMass)
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j m : Fin N} {D g : ℕ} {V : Type} [Fintype V]
  {L : Filter (ℕ × ℕ)} {A : Ultrafilter (ℕ × ℕ)} {H : ℕ → ℝ}

/-- Permutations with fixed points do not enter the trace-zero expansion. -/
def masses (h : Threshold.BoundaryState β ν) (i j : Fin N) (D : ℕ)
    (A : Ultrafilter (ℕ × ℕ)) : Masses := fun g V _ z σ =>
  if ∀ v, σ v ≠ v then limUnder (A : Filter (ℕ × ℕ)) fun a =>
    cellMass h i j D a.1 a.2 g V (Fintype.equivFin V) z σ else 0

theorem tendsto_masses (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hf : Chain.IsFree i j ν) (hA : (A : Filter (ℕ × ℕ)) ≤ lattice)
    (D g : ℕ) (z : V → Cell) (σ : Equiv.Perm V) (hσ : ∀ v, σ v ≠ v) :
    Tendsto (fun a : ℕ × ℕ => cellMass h i j D a.1 a.2 g V (Fintype.equivFin V) z σ) A
      (𝓝 (masses h i j D A g V z σ)) := by
  obtain ⟨C, hC⟩ := bounded h hij hm hjm hf D g (Fintype.equivFin V) z hσ
  let F := fun a : ℕ × ℕ => cellMass h i j D a.1 a.2 g V (Fintype.equivFin V) z σ
  obtain ⟨x, _, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_Icc (a := (0 : ℝ)) (b := C)) (A.map F) (hA hC)
  have h1 : Tendsto F A (𝓝 x) := hx
  rw [masses, ite_eq_left hσ, h1.limUnder_eq]
  exact h1

theorem converges (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hf : Chain.IsFree i j ν) (hA : (A : Filter (ℕ × ℕ)) ≤ lattice) (D : ℕ) :
    Converges h i j D A (masses h i j D A) :=
  fun g _ _ z σ _ hσ => tendsto_masses h hij hm hjm hf hA D g z σ hσ

theorem nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hf : Chain.IsFree i j ν) (hA : (A : Filter (ℕ × ℕ)) ≤ lattice)
    (D g : ℕ) (z : V → Cell) (σ : Equiv.Perm V) : 0 ≤ masses h i j D A g V z σ := by
  by_cases hσ : ∀ v, σ v ≠ v
  · exact ge_of_tendsto (tendsto_masses h hij hm hjm hf hA D g z σ hσ)
      (.of_forall fun _ => Duration.cellMass_nonneg h hij _ _ _ _ _ _ _)
  · rw [masses, ite_eq_right hσ]

theorem empty [IsEmpty V] (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hf : Chain.IsFree i j ν) (hA : (A : Filter (ℕ × ℕ)) ≤ lattice)
    (D g : ℕ) (z : V → Cell) (σ : Equiv.Perm V) : masses h i j D A g V z σ = 1 :=
  tendsto_nhds_unique (tendsto_masses h hij hm hjm hf hA D g z σ fun v => isEmptyElim v)
    (tendsto_const_nhds.congr fun _ => (Duration.cellMass_empty h hij _ _ _ _ _ _ _).symm)

theorem bound {h : Threshold.BoundaryState β ν} {M : Masses} [NeBot L]
    (hc : Converges h i j D L M) (hL : L ≤ lattice) (hB : Duration.CellBound h i j D H)
    (z : V → Cell) (σ : Equiv.Perm V) (hz : Apart z) (hD : ∀ v, z v ∈ cube D g)
    (hσ : ∀ v, σ v ≠ v) :
    M g V z σ ≤ H (Fintype.card V) * ∏ v, side g ^ 3 * near g (z v) (z (σ v)) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact le_of_tendsto (hc _ _ z σ hD hσ) (hL (hB _ _ _ z σ hz hD hσ ε hε))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State
end
