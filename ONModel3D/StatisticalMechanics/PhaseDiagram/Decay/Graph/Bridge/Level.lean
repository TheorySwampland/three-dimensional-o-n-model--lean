module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Table

/-! The vector model with squared radii `q` left at the sites, traceaxis/active.md. The
radii are absorbed in the couplings and in the labels. Up to one factor which does not
depend on the observable it is the mixture of planar tables at the total radii `q`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
open StatisticalMechanics.LeeYang (mean partition)
open LayerBridge.Capacity (exchange)
open Product (labels table value)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (Reading Z act mix)
open QuantumFieldTheory.SpinField.Critical.Charge (coord Transverse spinProj)
open Duration Duration.Cut
open MvPolynomial (X C)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}

omit [Fintype I] [Fintype E] in
/-- The couplings at the squared radii `q`. -/
def dim (u v : E → I) (J : E → ℝ) (q : I → ℝ) (e : E) : ℝ := J e * √(q (u e)) * √(q (v e))

omit [Fintype I] in
/-- A window with the radii left at its sites. -/
def shade (q f : I → ℝ) (x : I) : ℝ := √(q x) * f x

/-- The mean of a table of labels and of a function `G` of the transverse parts, when the
squared radii `q` are left at the sites. -/
def level (u v : E → I) (J : E → ℝ) (i j : Fin N) (q : I → ℝ) (G : (I → Transverse i j) → ℝ)
    (P M : Multiset (I → ℝ)) : ℝ :=
  mean (exchange u v (dim u v J q)) fun σ =>
    (labels i j (P.map (shade q)) (M.map (shade q)) σ).re *
      G fun x => √(q x) • (spinProj i j (σ x)).val

omit [Fintype I] in
/-- A finite graph with nonnegative couplings. -/
def graph (u v : E → I) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) : Bridge.Graph I E := ⟨u, v, J, hJ⟩

/-- The table of labels as a polynomial with nonnegative coefficients. -/
def tablet (P M : Multiset (I → ℝ)) : Cut.Poly I :=
  (P.map fun f => ∑ x, C (f x).toNNReal * X (Sum.inl x)).prod *
    (M.map fun f => outer fun x => (f x).toNNReal).prod

theorem planar_positive (w : I → ℂ) {f : I → ℝ} (hf : 0 ≤ f) :
    planar w (∑ x, C (f x).toNNReal * X (Sum.inl x)) = ∑ x, (f x : ℂ) * w x := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul]
  simp only [planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    Sum.elim_inl]
  exact congrArg (· * w x) (congrArg Complex.ofReal (Real.coe_toNNReal _ (hf x)))

theorem planar_negative (w : I → ℂ) {f : I → ℝ} (hf : 0 ≤ f) :
    planar w (outer fun x => (f x).toNNReal) = conj (∑ x, (f x : ℂ) * w x) := by
  rw [outer, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal]
  simp only [planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    Sum.elim_inr]
  exact congrArg (· * conj (w x)) (congrArg Complex.ofReal (Real.coe_toNNReal _ (hf x)))

theorem planar_tablet {P M : Multiset (I → ℝ)} (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f)
    (q : I → ℝ) (σ : I → Spin N) :
    planar (fun x => (√(q x) : ℂ) * coord i j (σ x)) (tablet P M) =
      labels i j (P.map (shade q)) (M.map (shade q)) σ := by
  have hs (f : I → ℝ) : ∑ x, (f x : ℂ) * ((√(q x) : ℂ) * coord i j (σ x)) =
      value i j (shade q f) σ :=
    Finset.sum_congr rfl fun x _ => by rw [shade, Complex.ofReal_mul]; ring
  rw [tablet, map_mul, map_multiset_prod, map_multiset_prod, labels, Multiset.map_map,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  congr 2 <;> refine Multiset.map_congr rfl fun f hf => ?_
  · exact (planar_positive _ (hP f hf)).trans (hs f)
  · exact (planar_negative _ (hM f hf)).trans (congrArg conj (hs f))

/-- Every variable carries the radius left at its site. -/
def dye (q : I → ℝ) : Cut.Poly I →ₐ[ℝ≥0] Cut.Poly I :=
  MvPolynomial.aeval (Sum.elim (fun x => C (NNReal.sqrt (q x).toNNReal) * X (Sum.inl x))
    fun x => C (NNReal.sqrt (q x).toNNReal) * X (Sum.inr x))

omit [Fintype I] in
theorem planar_dye {q : I → ℝ} (hq : 0 ≤ q) (w : I → ℂ) (f : Cut.Poly I) :
    planar w (dye q f) = planar (fun x => (√(q x) : ℂ) * w x) f := by
  have hs (x : I) : (algebraMap ℝ≥0 ℂ) (NNReal.sqrt (q x).toNNReal) = (√(q x) : ℂ) := by
    change ((NNReal.sqrt (q x).toNNReal : ℝ) : ℂ) = _
    rw [Real.coe_sqrt, Real.coe_toNNReal _ (hq x)]
  induction f using MvPolynomial.induction_on with
  | C c => simp [dye, planar]
  | add f h hf hh => simp only [map_add, hf, hh]
  | mul_X f x hf =>
    rw [map_mul, map_mul, map_mul, hf]
    rcases x with x | x <;>
      simp [dye, planar, hs, Complex.conj_ofReal]

variable (g : Bridge.Graph I E)

/-- The table at the product of radii is the table of the stretched graph. -/
theorem value_dye {q s : I → ℝ} (hq : 0 ≤ q) (f : Cut.Poly I) :
    Duration.Cut.value (stretch g q) (dye q f) s = Duration.Cut.value g f (q * s) := by
  have hn : (Duration.Cut.value (stretch g q) (dye q f) s).toReal =
      (Duration.Cut.value g f (q * s)).toReal := by
    rw [← integral_planar, ← integral_planar]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have hw : (stretch g q).weaken s = g.weaken (q * s) := by
      funext e
      change g.coupling e * √(q (g.left e)) * √(q (g.right e)) * √(s (g.left e)) *
        √(s (g.right e)) = g.coupling e * √(q (g.left e) * s (g.left e)) *
          √(q (g.right e) * s (g.right e))
      rw [Real.sqrt_mul (hq _), Real.sqrt_mul (hq _)]
      ring
    have hp : (fun x => (√(q x) : ℂ) * ((√(s x) : ℂ) * (z x : ℂ))) =
        fun x => (√((q * s) x) : ℂ) * (z x : ℂ) := by
      funext x
      rw [Pi.mul_apply, Real.sqrt_mul (hq x), Complex.ofReal_mul, mul_assoc]
    change (planar _ (dye q f)).re * XY.angleWeight g.charge ((stretch g q).weaken s) 1 z = _
    rw [planar_dye hq, hp, hw]
  exact (ENNReal.toReal_eq_toReal_iff' (value_ne_top _ _ _) (value_ne_top _ _ _)).mp hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
