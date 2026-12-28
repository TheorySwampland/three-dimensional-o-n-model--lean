module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Family

/-! # Splitting off the two faces normal to a given axis -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

abbrev Axes (d : ℕ) := {j : Fin 3 // d ≤ j.val}

abbrev Panel (K : Type) (d : ℕ) := K × Axes d × Bool

def first (i : Fin 3) (b : Bool) (x : K) : Panel K i.val := (x, ⟨i, le_rfl⟩, b)

def later (i : Fin 3) (x : Panel K (i.val+1)) : Panel K i.val :=
  (x.1, ⟨x.2.1.val, Nat.le_of_succ_le x.2.1.property⟩, x.2.2)

def divide (i : Fin 3) (K : Type) :
    K ⊕ (K ⊕ Panel K (i.val+1)) ≃ Panel K i.val where
  toFun := Sum.elim (first i true) (Sum.elim (first i false) (later i))
  invFun := fun x =>
    if h : x.2.1.val = i then
      if x.2.2 then .inl x.1 else .inr (.inl x.1)
    else .inr (.inr (x.1, ⟨x.2.1.val, by have := x.2.1.property; omega⟩, x.2.2))
  left_inv := by
    rintro (x | (x | ⟨x, ⟨j,hj⟩, b⟩))
    · simp [first]
    · simp [first]
    · have hn : j ≠ i := by omega
      simp [later, hn]
  right_inv := by
    rintro ⟨x, ⟨j,hj⟩, b⟩
    by_cases h : j = i
    · subst j
      cases b <;> simp [first]
    simp [later,h]

def faceEnd (P : Family (Panel K i.val)) (b : Bool) : Family K :=
  P.sub (first i b)

def tailGroup (P : Family (Panel K i.val)) : Family (Panel K (i.val+1)) :=
  P.sub (later i)

def fixedGroup (P : Family (Panel K i.val)) : Family (K ⊕ Panel K (i.val+1)) :=
  (faceEnd P false).join (tailGroup P)

variable {P : Family (Panel K i.val)}

private theorem first_injective (i : Fin 3) (b : Bool) :
    Function.Injective (first (K := K) i b) :=
  fun _ _ h => congrArg Prod.fst h

theorem good_end (h : P.Good L n m) (b : Bool) :
    (faceEnd P b).Good L n m :=
  Family.Good.sub h (first_injective _ _)

theorem good_tail (h : P.Good L n m) : (tailGroup P).Good L n m := by
  refine Family.Good.sub h ?_
  rintro ⟨x, ⟨j,hj⟩, b⟩ ⟨y, ⟨k,hk⟩, c⟩ he
  simp only [later, Prod.mk.injEq, Subtype.mk.injEq] at he ⊢
  exact he

theorem good_fixed (h : P.Good L n m) : (fixedGroup P).Good L n m := by
  refine Family.Good.join (good_end h false) (good_tail h) ?_
  intro a x hx b y hy
  refine h.apart (show first i false a ≠ later i b from ?_) x hx y hy
  intro he
  have he' : i = b.2.1.val := congrArg (fun t : Panel K i.val => t.2.1.val) he
  have hb := b.2.1.property
  omega

variable [Fintype K]

theorem value_split (P : Family (Panel K i.val)) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (σ : SpinConfiguration 2) :
    P.value ν σ = (faceEnd P true).value ν σ * (fixedGroup P).value ν σ := by
  rw [← P.value_sub ν (divide i K) σ]
  unfold Family.value Move.word
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  rfl

theorem mean_eq_start (P : Family (Panel K i.val)) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (f : Observable) :
    P.mean ν f = moment ν ((faceEnd P true).value ν) (f * (fixedGroup P).value ν) 0 := by
  rw [Family.mean, moment, QFTInfra.LatticeMaximalCorrelation.shift_zero]
  exact integral_congr_ae (.of_forall fun σ => by simp only [value_split P ν σ, Pi.mul_apply]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
