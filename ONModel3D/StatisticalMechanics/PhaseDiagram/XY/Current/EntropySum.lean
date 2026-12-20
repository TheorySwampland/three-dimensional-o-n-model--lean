module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyChain
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! A finite collection of blocks in a countable box. Given the exterior
state, the reference law factors over the interiors. The observed law can
have arbitrary dependencies among the interiors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X W Y : Type*} {n : ℕ}

private def separateBlock (p : X × (Fin (n+1) → Y)) : (X × (Fin n → Y)) × Y :=
  ((p.1,Fin.tail p.2),p.2 0)

private theorem separateBlock_preimage (x : X) (z : Fin n → Y) (y : Y) :
    separateBlock ⁻¹' {((x,z),y)} =
      {(x,Fin.cons (α := fun _ : Fin (n+1) => Y) y z)} := by
  ext ⟨w,v⟩
  simp only [Set.mem_preimage,Set.mem_singleton_iff,separateBlock,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,(Fin.cons_self_tail v).symm⟩
  · rintro ⟨rfl,rfl⟩
    simp

variable [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]

theorem compProd_singleton [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (Q : Measure X) [IsFiniteMeasure Q] (K : Kernel X Y) [IsMarkovKernel K] (x : X) (y : Y) :
    (Q ⊗ₘ K) {(x,y)} = Q {x} * K x {y} := by
  rw [← Set.singleton_prod_singleton,Measure.compProd_apply_prod (measurableSet_singleton x)
    (measurableSet_singleton y),lintegral_singleton,mul_comm]

variable [Countable X] [MeasurableSingletonClass X]

/-- Independent interiors conditionally on the outer state. Each `g i`
reads the finite exterior window for block `i`. -/
def blockKernel (K : Kernel W Y) (g : Fin n → X → W) : Kernel X (Fin n → Y) :=
  Kernel.ofFunOfCountable fun x => Measure.pi fun i => K (g i x)

instance (K : Kernel W Y) [IsMarkovKernel K] (g : Fin n → X → W) :
    IsMarkovKernel (blockKernel K g) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (Measure.pi fun i => K (g i x))
    infer_instance

variable [MeasurableSingletonClass Y]

theorem blockKernel_singleton (Q : Measure X) [IsFiniteMeasure Q] (K : Kernel W Y)
    [IsMarkovKernel K] (g : Fin n → X → W) (x : X) (y : Fin n → Y) :
    (Q ⊗ₘ blockKernel K g) {(x,y)} = Q {x} * ∏ i, K (g i x) {y i} := by
  rw [compProd_singleton]
  exact congrArg (Q {x} * ·) (Measure.pi_singleton (fun i => K (g i x)) y)

variable [Countable Y]

private theorem separateBlock_reference (Q : Measure X) [IsFiniteMeasure Q] (K : Kernel W Y)
    [IsMarkovKernel K] (g : Fin (n+1) → X → W) :
    (Q ⊗ₘ blockKernel K g).map separateBlock =
      (Q ⊗ₘ blockKernel K (Fin.tail g)) ⊗ₘ
        K.comap (fun p : X × (Fin n → Y) => g 0 p.1) (measurable_of_countable _) := by
  apply Measure.ext_of_singleton
  rintro ⟨⟨x,z⟩,y⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    separateBlock_preimage,blockKernel_singleton,compProd_singleton,blockKernel_singleton,
    Fin.prod_univ_succ,Fin.cons_zero,Kernel.comap_apply]
  simp only [Fin.cons_succ,Fin.tail]
  ac_rfl

variable [Nonempty Y]

/-- Sum the local conditional costs. At every step retain the other
interior blocks for the chain rule and discard them in the local term. -/
theorem sum_localKL_le (Q : Measure X) [IsFiniteMeasure Q] (K : Kernel W Y)
    [IsMarkovKernel K] (g : Fin n → X → W) (P : Measure (X × (Fin n → Y)))
    [IsFiniteMeasure P] :
    ∑ i, localKL (P.map (fun p => (g i p.1,p.2 i))) K ≤ klDiv P (Q ⊗ₘ blockKernel K g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f := fun p : X × (Fin n → Y) => g 0 p.1
    have hf := measurable_of_countable f
    have hd : Measurable (separateBlock (X := X) (Y := Y) (n := n)) := measurable_of_countable _
    have hu := klDiv_map_le P (Q ⊗ₘ blockKernel K g) hd
    rw [separateBlock_reference] at hu
    have hs := klDiv_add_localKL_le (P.map separateBlock) (Q ⊗ₘ blockKernel K (Fin.tail g)) K hf
    have h0 : (P.map separateBlock).map (Prod.map f id) =
        P.map (fun p => (g 0 p.1,p.2 0)) := by
      rw [Measure.map_map (hf.prodMap measurable_id) hd]
      rfl
    rw [h0] at hs
    have ht := ih (Fin.tail g) (P.map separateBlock).fst
    have he (i : Fin n) : (P.map separateBlock).fst.map (fun p => (Fin.tail g i p.1,p.2 i)) =
        P.map (fun p => (g i.succ p.1,p.2 i.succ)) := by
      unfold Measure.fst
      rw [Measure.map_map measurable_fst hd,Measure.map_map (measurable_of_countable _)
        (measurable_fst.comp hd)]
      rfl
    simp_rw [he] at ht
    rw [Fin.sum_univ_succ,add_comm]
    exact (add_le_add ht le_rfl).trans (hs.trans hu)

/-- If all windows have one law `R`, a pointwise factorization of the
reference masses gives one copy of its conditional cost per block. -/
theorem mul_localKL_le (P Q : Measure (X × (Fin n → Y))) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (K : Kernel W Y) [IsMarkovKernel K] (g : Fin n → X → W)
    (R : Measure (W × Y))
    (hq : ∀ x y, Q {(x,y)} = Q.fst {x} * ∏ i, K (g i x) {y i})
    (hr : ∀ i, P.map (fun p => (g i p.1,p.2 i)) = R) :
    (n : ℝ≥0∞) * localKL R K ≤ klDiv P Q := by
  have he : Q.fst ⊗ₘ blockKernel K g = Q := by
    apply Measure.ext_of_singleton
    rintro ⟨x,y⟩
    exact (blockKernel_singleton Q.fst K g x y).trans (hq x y).symm
  have h := sum_localKL_le Q.fst K g P
  simpa only [he,hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
