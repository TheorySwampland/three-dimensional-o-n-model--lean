module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Complete

/-! One public stopping index per candidate. At the start the record
consists of true boxes. A retained center subsequently carries either
its current true wall or the magnetic reading at its first failed level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale
open Trial.Magnetic (Entry old fresh)
open Budget.Geometry (location kept cell border)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {U : Finset Site}

def wall (o : Site) : ℕ → Finset Site
  | 0 => move o (box t.r)
  | i+1 => border (t.mesh i) 1 (cell (t.mesh i) o)

def exactAt (ω : t.Ω U) (b : ↥(t.B U)) (i : ℕ) : Finset Entry :=
  old (truth (t.wall (location t.r ω b) i))

def trialAt (ω : t.Ω U) (b : ↥(t.B U)) (i : ℕ) : Finset Entry :=
  fresh {t.tag U ω b i}

def response (ω : t.Ω U) (b : ↥(t.B U)) (i : ℕ) (j : t.StopIndex) :=
  if j.val < i then t.trialAt ω b j.val else t.exactAt ω b i

def selected (ω : t.Ω U) := kept t.r (t.V U) ω

/-- S is the set already processed at level i. -/
def stage (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (z : t.Stops U) :=
  (t.selected ω).biUnion fun b => t.response ω b (if b ∈ S then i+1 else i) (z b)

def other (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (z : t.Stops U) (b : ↥(t.B U)) :=
  ((t.selected ω).erase b).biUnion fun c => t.response ω c (if c ∈ S then i+1 else i) (z c)

variable {i : ℕ} (ω : t.Ω U) {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

theorem before (hb : b ∈ t.selected ω) (hu : b ∉ S) (i : ℕ) (z : t.Stops U)
    (j : t.StopIndex) :
    t.stage ω i S (Function.update z b j) = t.other ω i S z b ∪ t.response ω b i j := by
  unfold stage other
  rw [← insert_erase hb,biUnion_insert,Function.update_self,ite_eq_right hu,
    erase_insert (notMem_erase _ _),union_comm]
  congr 1
  exact biUnion_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]

theorem after (hb : b ∈ t.selected ω) (S : Finset ↥(t.B U)) (i : ℕ) (z : t.Stops U)
    (j : t.StopIndex) :
    t.stage ω i (insert b S) (Function.update z b j) =
      t.other ω i S z b ∪ t.response ω b (i+1) j := by
  unfold stage other
  rw [← insert_erase hb,biUnion_insert,Function.update_self,ite_eq_left (mem_insert_self _ _),
    erase_insert (notMem_erase _ _),union_comm]
  congr 1
  refine biUnion_congr rfl fun x hx => ?_
  have h := ne_of_mem_erase hx
  simp only [Function.update_of_ne h,mem_insert,h,false_or]

theorem stage_zero (z : t.Stops U) :
    t.stage ω 0 ∅ z = old (truth (t.A U ω)) := by
  simp only [stage,notMem_empty,ite_false,response,Nat.not_lt_zero,exactAt,wall,selected,
    A,Geometry.observed,old,truth,biUnion_image]

theorem advance (i : ℕ) (z : t.Stops U) :
    t.stage ω i (t.selected ω) z = t.stage ω (i+1) ∅ z := by
  exact biUnion_congr rfl fun b hb => by simp only [hb,ite_true,notMem_empty,ite_false]

theorem other_update (b : ↥(t.B U)) (S : Finset ↥(t.B U)) (i : ℕ)
    (z : t.Stops U) (j : t.StopIndex) :
    t.other ω i S (Function.update z b j) b = t.other ω i S z b :=
  biUnion_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
