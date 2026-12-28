module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Erase

/-! Only letters in the three-neighborhood of a block enter its
local conditional law. Removing all the other letters leaves the
pinned Gibbs update unchanged, for each possible set of pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (tile width ball center)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L n : ℕ} (P : Sensor A c L)

def rows (n : ℕ) (v : Site) := Finset.univ.filter (fun i : ↥(box n) => i.val ∈ move v (box 3))

def restricted (y : Word A n) (v : Site) (i : ↥(box n) × Fin 2) : Observable :=
  if i.1 ∈ rows n v then P.code y i else 0

theorem restricted_measurable (y : Word A n) (v : Site) (i : ↥(box n) × Fin 2) :
    Measurable (P.restricted y v i) := by
  unfold restricted
  split
  · exact P.measurable_code y i
  exact measurable_const

theorem restricted_local (y : Word A n) (v : Site) (i : ↥(box n) × Fin 2) :
    Block.Local L (P.restricted y v i) := by
  unfold restricted
  split
  · exact P.local_code y i
  exact ⟨∅,fun _ _ _ => rfl,fun _ h => False.elim h⟩

theorem restricted_same (y : Word A n) (v : Site) :
    Block.Same c L (P.code y) (P.measurable_code y) 0 v
      (P.restricted y v) (P.restricted_measurable y v) 0 := by
  intro J _
  funext σ
  refine Posterior.conditioned_erase _ _ _ _ _ _ _ _ fun i => ?_
  by_cases hi : i.1 ∈ rows n v
  · exact .inl ⟨(ite_eq_left hi).symm,rfl⟩
  refine .inr ⟨(P.code_depends y i).mono ?_,?_⟩
  · intro x hx h
    have hm := Block.mem_ball.mp (Finset.mem_sdiff.mp h).1
    rw [Block.mem_tile.mp hx] at hm
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩)
  rw [restricted,ite_eq_right hi]
  exact fun _ _ _ => rfl

def localError (v : Site) (y : Word A n) : Observable :=
  Block.mark c L (P.restricted y v) (P.restricted_measurable y v) 0 v

theorem localError_test (v : Site) (y : Word A n) :
    Gap.Report.Test (P.localError v y) 1 :=
  Block.mark_test ..

theorem localError_mem (v : Site) (y : Word A n) (σ : Ω) :
    P.localError v y σ ∈ Set.Icc (0 : ℝ) 1 :=
  Block.mark_range ..

theorem localError_support (v : Site) (y : Word A n) :
    DependsOn (P.localError v y) (ball c L v 4 : Set Site) :=
  Block.mark_depends _ _ _ _ _ _ (P.restricted_local y v)

theorem localError_word {v : Site} {y z : Word A n} (h : ∀ i ∈ rows n v, y i = z i) :
    P.localError v y = P.localError v z := by
  have he : P.restricted y v = P.restricted z v := by
    funext i σ
    unfold restricted
    split
    · rename_i hi
      simp only [code,h _ hi]
    rfl
  unfold localError
  congr 1

def rate (V : Finset Site) (y : Word A n) :
    Probe.Score (Block.spins c L) V (Block.conditional c L (P.code y) (P.measurable_code y) 0) :=
  Block.score c L V ∅ (P.code y) (P.measurable_code y) 0 (P.restricted y)
    (P.restricted_measurable y) (fun _ => 0) (fun v _ _ => P.restricted_local y v)
    (fun v _ _ => P.restricted_same y v)

def world (V : Finset Site) (y : Word A n) : Probe.World Ω V :=
  Block.world c L (P.code y) (P.measurable_code y) 0 (P.local_code y) (P.rate V y)

theorem world_score {V : Finset Site} {v : Site} (hv : v ∈ V) (y : Word A n) :
    (P.world V y).score v = P.localError v y := by
  simp [world,Block.world,rate,Block.score,Block.costAt,hv,localError]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
