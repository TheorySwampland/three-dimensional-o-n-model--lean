module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Edge
public import UniqueCFT.Entropy.Pulse.Cap

/-! The chart is bounded and its exterior is a single algebra.
Relative commutant closure of each requested region supplies the
four dualities used for the crossing identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {ι : Type*} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {U A B S : Finset ι} {f : Finset ι → ℝ}

open Refined.Valuation Finset

def outside (M : Finset ι → VonNeumannAlgebra H) := (M univ).commutant

def Exact (M : Finset ι → VonNeumannAlgebra H) (S : Finset ι) : Prop :=
  cap (outside M) (M S) = M Sᶜ

theorem Exact.dual (h : Exact M S) : (M Sᶜ).commutant = join (outside M) (M S) := by
  rw [← h,cap,VonNeumannAlgebra.commutant_commutant]

theorem Exact.truncate (h : Exact M S) : truncateRail (M univ) (M S) = M Sᶜ := by
  rw [truncateRail_eq]
  exact h

structure Bounded (M : Finset ι → VonNeumannAlgebra H) (Ω : H) : Prop extends Partition M where
  vacuum : Vacuum Ω
  test : ∀ S, (spatialGain Ω).test (M S)
  exterior : Approximable (outside M)

namespace Bounded

variable (m : Bounded M Ω)
include m

theorem mono (h : U ⊆ A) : M U ≤ M A := by
  calc
    M U ≤ join (M U) (M A) := le_join_left ..
    _ = M A := by rw [← m.union,union_eq_right.mpr h]

theorem apart (S : Finset ι) : Apart (outside M) (M S) := anti (m.mono (subset_univ S))

theorem empty : Exact M ∅ := by
  have h : M ∅ ≤ outside M := m.local_comm (disjoint_empty_left _)
  have he : join (outside M) (M ∅) = outside M :=
    (join_le.mpr ⟨le_rfl,h⟩).antisymm (le_join_left ..)
  rw [Exact,cap,he,outside,VonNeumannAlgebra.commutant_commutant,compl_empty]

theorem triple (hu : Disjoint U A) (hv : Disjoint U B) (ha : Disjoint A B) :
    Form.Triple (M U) (M B) (M A) :=
  ⟨m.matrix U,m.matrix B,m.matrix A,m.local_comm hv,m.local_comm hu,m.local_comm ha.symm⟩

theorem outer (hu : Disjoint U A) : Form.Triple (M U) (outside M) (M A) :=
  ⟨m.matrix U,m.exterior,m.matrix A,(m.apart U).symm,m.local_comm hu,m.apart A⟩

theorem measured (x : H) (U A B : Finset ι) :
    observed M x U A B = delta x (M U) (M A) (M B) := by
  rw [observed,m.union,delta]

theorem opposite (hu : Disjoint U A) (hv : Disjoint U B) (ha : Disjoint A B)
    (h : Exact M U) (h₁ : Exact M (U ∪ A)) (h₂ : Exact M (U ∪ B))
    (h₃ : Exact M (U ∪ A ∪ B)) :
    Opposite (join (M U) (outside M)) (M (rest U A B)) (M A) (M B) := by
  obtain ⟨h₄,h₅,h₆⟩ := complement_cut hu hv ha
  have he : U ∪ B ∪ A = U ∪ A ∪ B := by rw [union_assoc,union_comm B A,← union_assoc]
  have hf : rest U A B ∪ B ∪ A = Uᶜ := by
    rw [union_assoc,union_comm B A,← union_assoc,h₆]
  constructor
  · rw [cap,join_comm (M U),join_assoc (outside M),join_assoc (outside M),← m.union,← m.union,he]
    exact h₃
  · rw [cap,join_comm (M U),join_assoc,← m.union,← m.union,h₅]
    exact h₁
  · rw [cap,← m.union,← m.union,hf,h.dual,join_comm]
  · rw [cap,← m.union,h₄,h₂.dual,join_comm (M U),join_assoc,← m.union]

end Bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Parity
