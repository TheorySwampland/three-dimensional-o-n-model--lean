module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Truncation

/-! Integrate a pointwise comparison of two block weights, once per
block per layer. In this form the exponential surface cost and the
cost of approximating a block weight can be taken to zero separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics
open scoped Topology InnerProductSpace

variable {X Y : Type} [TopologicalSpace Y] {m L : ℕ} [NeZero L]
  {K K' : Kernel Y} {ε : ℝ}

def evaluate (K : Kernel Y) (x y : Y) := K x y

theorem cyclic_compare {U : X → ℝ} (hu : ∀ x, 0 ≤ U x)
    (R : X → Fin m → Y) (h : Positive K) (he : ∀ x y, K x y ≤ Real.exp ε * K' x y)
    (x : ZMod L → X) :
    cyclic U (blockLink R (evaluate K)) x ≤ Real.exp ((L:ℝ) * m * ε) *
      cyclic U (blockLink R (evaluate K')) x := by
  have hb (a b : X) : blockLink R (evaluate K) a b ≤
      Real.exp ε ^ m * blockLink R (evaluate K') a b := by
    refine (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (h (R a i) (R b i)).le) (fun i _ => he (R a i) (R b i))).trans_eq ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rfl
  let A := fun j => U (x j) * blockLink R (evaluate K) (x j) (x (j+1))
  let B := fun j => U (x j) * blockLink R (evaluate K') (x j) (x (j+1))
  have hp (j) : 0 ≤ A j := mul_nonneg (hu _) (Finset.prod_nonneg fun _ _ => (h _ _).le)
  have hh (j) : A j ≤ Real.exp ε ^ m * B j :=
    (mul_le_mul_of_nonneg_left (hb _ _) (hu _)).trans_eq (mul_left_comm _ _ _)
  refine (Finset.prod_le_prod₀ (fun j _ => hp j) (fun j _ => hh j)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,ZMod.card,
    ← Real.exp_natCast_mul,← Real.exp_natCast_mul,mul_assoc]
  rfl

variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X]
  [CompactSpace Y] {U : X → ℝ} {R : X → Fin m → Y}

omit [SecondCountableTopology X] [CompactSpace X] in
theorem cyclic_continuous (hU : Continuous U) (hR : Continuous R) (K : Kernel Y)
    (L : ℕ) [NeZero L] :
    Continuous (cyclic (L := L) U (blockLink R (evaluate K))) := by
  have hr (k : ZMod L) (i : Fin m) : Continuous (fun x : ZMod L → X => R (x k) i) :=
    (continuous_apply i).comp (hR.comp (continuous_apply k))
  exact continuous_finsetProd Finset.univ fun k _ => (hU.comp (continuous_apply k)).mul
    (continuous_finsetProd Finset.univ fun i _ =>
      (K.continuous.comp (hr k i)).eval (hr (k+1) i))

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem integral_compare (hU : Continuous U) (hu : ∀ x, 0 ≤ U x)
    (hR : Continuous R) (h : Positive K) (he : ∀ x y, K x y ≤ Real.exp ε * K' x y)
    (L : ℕ) [NeZero L] :
    periodicIntegral μ L U R (evaluate K) ≤
      Real.exp ((L:ℝ) * m * ε) * periodicIntegral μ L U R (evaluate K') := by
  rw [periodicIntegral,periodicIntegral,← integral_const_mul]
  exact integral_mono
    ((cyclic_continuous hU hR K L).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((cyclic_continuous hU hR K' L).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) (cyclic_compare hu R h he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
