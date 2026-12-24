module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrals over a cycle of layers. With at least two layers the product of
the kernels integrates to the pairing of the columns with a power of the
operator, center-plane/tilt-cost.md, lines 60–79. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory Filter

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y} [IsFiniteMeasure μ]

omit [R1Space Y] in
/-- Integration over one more layer. -/
theorem integral_cons (m : ℕ) {F : (Fin (m+1) → Y) → ℂ} (hF : Continuous F) :
    (∫ s, F s ∂Measure.pi fun _ : Fin (m+1) => μ) =
      ∫ y, ∫ s, F (Fin.cons y s) ∂(Measure.pi fun _ : Fin m => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0).symm
  have he (p : Y × (Fin m → Y)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Y) 0).symm p = Fin.cons p.1 p.2 := by
    exact Fin.insertNth_zero' p.1 p.2
  rw [← h.integral_comp' F, integral_prod]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    exact congrArg F (he (y, s))
  · have hc : Continuous fun p : Y × (Fin m → Y) => F (Fin.cons p.1 p.2) :=
      hF.comp (Continuous.finCons continuous_fst continuous_snd)
    refine (integrable_of_continuous (μ.prod (Measure.pi fun _ : Fin m => μ)) hc).congr
      (Eventually.of_forall fun p => ?_)
    exact congrArg F (he p).symm

/-- The product of the kernels along a chain which starts at a given point. -/
def chain (K : C(Y × Y, ℂ)) (m : ℕ) (x : Y) (s : Fin (m+1) → Y) : ℂ :=
  K (x, s 0) * ∏ k : Fin m, K (s k.castSucc, s k.succ)

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem continuous_chain (K : C(Y × Y, ℂ)) (m : ℕ) :
    Continuous fun p : Y × (Fin (m+1) → Y) => chain K m p.1 p.2 := by
  have h (k : Fin (m+1)) : Continuous fun p : Y × (Fin (m+1) → Y) => p.2 k :=
    (continuous_apply k).comp continuous_snd
  exact (K.continuous.comp (continuous_fst.prodMk (h 0))).mul
    (continuous_finsetProd _ fun k _ => K.continuous.comp ((h _).prodMk (h _)))

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem chain_cons (K : C(Y × Y, ℂ)) (m : ℕ) (x y : Y) (s : Fin (m+1) → Y) :
    chain K (m+1) x (Fin.cons y s) = K (x, y) * chain K m y s := by
  unfold chain
  rw [Fin.prod_univ_succ]
  rfl

theorem op_pow_eq_chain (K : C(Y × Y, ℂ)) (g : C(Y, ℂ)) (m : ℕ) (x : Y) :
    ((op μ K)^(m+1)) g x =
      ∫ s, chain K m x s * g (s (Fin.last m)) ∂Measure.pi fun _ : Fin (m+1) => μ := by
  have hc (m : ℕ) (x : Y) : Continuous fun s : Fin (m+1) → Y => chain K m x s * g (s (Fin.last m)) :=
    ((continuous_chain K m).comp (Continuous.prodMk_right x)).mul
      (g.continuous.comp (continuous_apply _))
  induction m generalizing x with
  | zero =>
    rw [show (op μ K)^(0+1) = op μ K from pow_one _, op_apply, integral_cons 0 (hc 0 x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have he (s : Fin 0 → Y) : chain K 0 x (Fin.cons y s) * g ((Fin.cons y s : Fin 1 → Y) (Fin.last 0)) =
        K (x, y) * g y := by
      unfold chain
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rfl
    dsimp only
    have hu : (Measure.pi fun _ : Fin 0 => μ) Set.univ = 1 := by
      rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
    simp only [he, integral_const, measureReal_def, hu, ENNReal.toReal_one, one_smul]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, op_apply, integral_cons (m+1) (hc (m+1) x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ih, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [chain_cons, mul_assoc]
    rfl

/-- The product of the kernels around a cycle. -/
def ring (K : C(Y × Y, ℂ)) (n : ℕ) (s : Fin (n+1) → Y) : ℂ := ∏ k, K (s k, s (k+1))

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem ring_cons (K : C(Y × Y, ℂ)) (m : ℕ) (y : Y) (s : Fin (m+1) → Y) :
    ring K (m+1) (Fin.cons y s) = chain K m y s * K (s (Fin.last m), y) := by
  unfold ring chain
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, mul_assoc]
  have h0 : (0 : Fin (m+1+1)) + 1 = Fin.succ 0 := by
    ext
    simp
  have hl : (Fin.last m).succ + 1 = (0 : Fin (m+1+1)) := by
    rw [Fin.succ_last, Fin.last_add_one]
  have hk (k : Fin m) : k.castSucc.succ + 1 = k.succ.succ := by
    rw [Fin.succ_castSucc, Fin.coeSucc_eq_succ]
  rw [h0, hl]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hk]
  rfl

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem continuous_ring (K : C(Y × Y, ℂ)) (n : ℕ) : Continuous (ring K n) :=
  continuous_finsetProd _ fun k _ =>
    K.continuous.comp ((continuous_apply k).prodMk (continuous_apply (k+1)))

/-- The cyclic integral is the pairing of the columns with a power. -/
theorem integral_ring {K : C(Y × Y, ℂ)} (hK : Hermitian K) (h : Positive μ (op μ K)) (m : ℕ) :
    (∫ s, ring K (m+1) s ∂Measure.pi fun _ : Fin (m+1+1) => μ) = (cycle μ K m : ℂ) := by
  rw [integral_cons (m+1) (continuous_ring K (m+1)), cycle, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  simp only [ring_cons]
  have h1 := op_pow_eq_chain (μ := μ) K (column K y) m y
  change _ = ∫ s, chain K m y s * K (s (Fin.last m), y) ∂_ at h1
  rw [← h1, pow_succ', mul_apply_eq_comp, hK.op_eq_dot]
  exact (h.pow m).eq_re (column K y)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
