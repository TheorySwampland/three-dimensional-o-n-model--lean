module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Ring
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The twisted partition function of a quotient of the lattice as an integral
over a ring of layers, continuity/fold-spectrum.md, sections 1 and 3. A chart
assigns to every site its layer and its position in the layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}

/-- The complex exponent of one edge with imaginary rotation `x`. -/
def bond (β : ℝ) (i j : Fin N) (x : ℝ) (s t : Spin N) : ℂ :=
  ((β * ⟪s.val, t.val⟫_ℝ + β * (Real.cosh x - 1) * contact i j s t : ℝ) : ℂ) +
    Complex.I * ((β * Real.sinh x * wedge i j s t : ℝ) : ℂ)

theorem bond_zero (β : ℝ) (i j : Fin N) (s t : Spin N) :
    bond β i j 0 s t = ((β * ⟪s.val, t.val⟫_ℝ : ℝ) : ℂ) := by
  simp [bond]

theorem wedge_swap (i j : Fin N) (s t : Spin N) : wedge i j t s = -wedge i j s t := by
  unfold wedge
  ring

theorem contact_swap (i j : Fin N) (s t : Spin N) : contact i j t s = contact i j s t := by
  unfold contact
  ring

theorem star_bond (β : ℝ) (i j : Fin N) (x : ℝ) (s t : Spin N) :
    star (bond β i j x s t) = bond β i j (-x) s t := by
  simp only [bond, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Real.cosh_neg, Real.sinh_neg, mul_neg, neg_mul, Complex.ofReal_neg]

theorem star_bond_swap (β : ℝ) (i j : Fin N) (x : ℝ) (s t : Spin N) :
    star (bond β i j x s t) = bond β i j x t s := by
  rw [star_bond]
  simp only [bond, Real.cosh_neg, Real.sinh_neg, real_inner_comm s.val t.val,
    contact_swap i j s t, wedge_swap i j s t, mul_neg, neg_mul]

theorem continuous_bond (β : ℝ) (i j : Fin N) (x : ℝ) :
    Continuous (fun z : Spin N × Spin N => bond β i j x z.1 z.2) := by
  have h (k : Fin N) : Continuous (fun s : Spin N => s.val k) :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtypeVal
  have hs (k : Fin N) : Continuous (fun z : Spin N × Spin N => z.1.val k) :=
    (h k).comp continuous_fst
  have ht (k : Fin N) : Continuous (fun z : Spin N × Spin N => z.2.val k) :=
    (h k).comp continuous_snd
  have hi : Continuous (fun z : Spin N × Spin N => ⟪z.1.val, z.2.val⟫_ℝ) :=
    (continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd)
  exact (Complex.continuous_ofReal.comp ((continuous_const.mul hi).add (continuous_const.mul
    (((hs i).mul (ht i)).add ((hs j).mul (ht j)))))).add (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (((hs i).mul (ht j)).sub ((hs j).mul (ht i))))))

variable {T : Type} [AddCommGroup T] [Fintype T]

/-- The exponent of the twisted weight as a sum over edges. -/
def exponent (β : ℝ) (p : Site →+ T) (i j : Fin N) (a : T × Fin 3 → ℝ) (σ : T → Spin N) : ℂ :=
  ∑ x, ∑ k : Fin 3, bond β i j (a (x, k)) (σ x) (σ (x + p (Pi.single k 1)))

/-- The twisted partition function. -/
def twisted (β : ℝ) (p : Site →+ T) (i j : Fin N) (a : T × Fin 3 → ℝ) : ℂ :=
  ∫ σ, Complex.exp (exponent β p i j a σ) ∂prior T N

theorem exponent_eq (β : ℝ) (p : Site →+ T) (i j : Fin N) (a : T × Fin 3 → ℝ)
    (σ : T → Spin N) :
    exponent β p i j a σ =
      twist Prod.fst (target p) (fun _ => β) i j a σ + (action β p σ : ℂ) := by
  simp only [exponent, bond, twist, action, torusEnergy, target, Fintype.sum_prod_type,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Complex.ofReal_add,
    Finset.sum_add_distrib]
  ring

theorem torusGain_eq (β : ℝ) (p : Site →+ T) (i j : Fin N) (a : T × Fin 3 → ℝ) :
    torusGain β p i j a =
      Real.log ((twisted β p i j a).re / partition (action (N := N) β p)) := by
  unfold torusGain gain ratio twisted
  simp only [exponent_eq, Complex.exp_add, Complex.ofReal_exp]

theorem twisted_zero (β : ℝ) (p : Site →+ T) (i j : Fin N) :
    twisted β p i j 0 = (partition (action (N := N) β p) : ℂ) := by
  rw [partition, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [exponent_eq, twist, Pi.zero_apply, Real.cosh_zero, sub_self, mul_zero, zero_mul,
    Real.sinh_zero, Finset.sum_const_zero, Complex.ofReal_zero, add_zero, zero_add,
    Complex.ofReal_exp]

variable {M : ℕ} {B : Type} [Fintype B]

/-- A configuration assembled from its layers. -/
def unroll (e : Fin M × B ≃ T) (τ : Fin M → B → Spin N) (x : T) : Spin N :=
  τ (e.symm x).1 (e.symm x).2

omit [AddCommGroup T] in
theorem measurePreserving_unroll (e : Fin M × B ≃ T) :
    MeasurePreserving (unroll e) (Measure.pi fun _ : Fin M => prior B N) (prior T N) := by
  have hm : Measurable (unroll (N := N) e) := Measurable.of_eval fun x =>
    (measurable_pi_apply (e.symm x).2).comp (measurable_pi_apply (e.symm x).1)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : unroll e ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun k : Fin M => Set.pi Set.univ fun b : B => s (e (k, b)) := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, unroll]
    exact ⟨fun h k b => by simpa using h (e (k, b)), fun h x => by simpa using h (e.symm x).1 (e.symm x).2⟩
  rw [h, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (fun k b => sphereLaw N (s (e (k, b))))]
  exact e.prod_comp fun x => sphereLaw N (s x)

/-- The twisted partition function is a ring of layers when its exponent splits
into contributions of neighbouring layers. -/
theorem twisted_eq_loop [NeZero M] (e : Fin M × B ≃ T) (β : ℝ) (p : Site →+ T) (i j : Fin N)
    (a : T × Fin 3 → ℝ) (G : ℕ → (B → Spin N) → (B → Spin N) → ℂ)
    (h : ∀ τ : Fin M → B → Spin N,
      exponent β p i j a (unroll e τ) = ∑ k : Fin M, G k (τ k) (τ (k + 1))) :
    twisted β p i j a = loop (prior B N) M (fun k x y => Complex.exp (G k x y)) := by
  have hc : AEStronglyMeasurable (fun σ : T → Spin N => Complex.exp (exponent β p i j a σ))
      (Measure.map (unroll e) (Measure.pi fun _ : Fin M => prior B N)) := by
    refine (Complex.continuous_exp.comp (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun k _ => ?_)).aestronglyMeasurable
    exact (continuous_bond β i j (a (x, k))).comp
      (f := fun σ : T → Spin N => (σ x, σ (x + p (Pi.single k 1)))) ((continuous_apply x).prodMk (continuous_apply (x + p (Pi.single k 1))))
  have hm := measurePreserving_unroll (N := N) e
  have hi := integral_map hm.measurable.aemeasurable hc
  rw [hm.map_eq] at hi
  rw [twisted, hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [h, cycle, Complex.exp_sum]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
