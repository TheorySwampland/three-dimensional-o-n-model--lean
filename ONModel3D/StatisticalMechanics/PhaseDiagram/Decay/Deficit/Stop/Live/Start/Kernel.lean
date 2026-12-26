module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Start.Initial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Block

/-! Identification of the kernels of the walk, both at the initial kept
density and at a general prefix of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ}

section Walk

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ}

theorem joint_eq (T : Walk μ K) (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K) (x : Fin r → V) :
    Low.cumulantAt T Q k ξ x = Tensor.joint (T.mean k ξ) Q x := by
  simp only [Low.cumulantAt,Low.kernel,Walk.moments,one_mul,Tensor.joint,Tensor.cumulant,
    Table.Partition.loga]

theorem joint_mean {E E' : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ}
    (hQ : ∀ x, Walk.Tame μ (Q x)) (h : ∀ F, Walk.Tame μ F → E F = E' F) (x : Fin r → V) :
    Tensor.joint E Q x = Tensor.joint E' Q x := by
  have h₁ : Table.Partition.moment E (fun i => Q (x i)) = Table.Partition.moment E' fun i => Q (x i) :=
    funext fun B => h _ (Walk.Tame.prod B fun i => hQ (x i))
  rw [Tensor.joint,Tensor.joint,← Table.Partition.cumul_apply,← Table.Partition.cumul_apply,
    Table.Partition.cumul,Table.Partition.cumul,h₁]

end Walk

section Kept

variable {S : Finset Site} {P : Protocol ↥S K} {q Q : ↥S → SpinConfiguration N → ℝ}
  {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ] {I : Type}
  {pass : I → Record K → SpinConfiguration N → ℝ} {g : ℕ → Record K → SpinConfiguration N → ℝ}
  (h : Keeping P q pass g) (hreg : Regular q μ)

theorem center_joint (hQ : ∀ x, Walk.Tame μ (Q x)) (k : ℕ) (ξ : Record K) {r : ℕ}
    (x : Fin r → ↥S) :
    Tensor.joint (center P q μ (g K) k ξ) Q x = Low.cumulantAt (h.walk hreg) Q k ξ x := by
  rw [joint_eq]
  refine joint_mean hQ (fun F hF => ?_) x
  rw [center,dense_kept h hreg k ξ hF,keep_mean h hreg k ξ hF]

end Kept

/-- The fixed zero-field kernels used in the static flow. -/
def pair (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (s w : ℝ)
    (x y : ↥(slab s w R)) := zero i j ν R (slab s w R) ![x,y]

def triple (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (s w : ℝ)
    (x y z : ↥(slab s w R)) := zero i j ν R (slab s w R) ![x,y,z]

theorem pair_symm (x y : ↥(slab s w R)) : pair i j ν R s w x y = pair i j ν R s w y x := by
  unfold pair zero
  rw [← Table.Partition.joint_equiv _ _ (Equiv.swap (0 : Fin 2) 1) ![y,x]]
  congr 1
  funext a
  fin_cases a <;> rfl

theorem triple_swap (x y z : ↥(slab s w R)) :
    triple i j ν R s w x y z = triple i j ν R s w y x z := by
  unfold triple zero
  rw [← Table.Partition.joint_equiv _ _ (Equiv.swap (0 : Fin 3) 1) ![y,x,z]]
  congr 1
  funext a
  fin_cases a <;> rfl

theorem triple_last (x y z : ↥(slab s w R)) :
    triple i j ν R s w x y z = triple i j ν R s w x z y := by
  unfold triple zero
  rw [← Table.Partition.joint_equiv _ _ (Equiv.swap (1 : Fin 3) 2) ![x,z,y]]
  congr 1
  funext a
  fin_cases a <;> rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
