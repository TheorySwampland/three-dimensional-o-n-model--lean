module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Ring
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel
import Mathlib.Analysis.Matrix.Order

/-! Reflection through bonds, continuity/fold-spectrum.md, section 1. The
layers carry one complex weight and are coupled by the positive kernel of the
scalar product. A complete folding conjugates the weight in every second cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory Matrix PhaseDiagram
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem trace_sandwich {P : Type*} [Fintype P] [DecidableEq P] (n : ℕ) (U : Matrix P P ℂ)
    (D : Fin n → Matrix P P ℂ) :
    trace (List.ofFn fun k => U * D k * Uᴴ).prod =
      trace (List.ofFn fun k => D k * (Uᴴ * U)).prod := by
  have h (l : List (Matrix P P ℂ)) : (l.map fun d => U * d * Uᴴ).prod * U =
      U * (l.map fun d => d * (Uᴴ * U)).prod := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, ih]
      simp only [mul_assoc]
  have h' (l : List (Matrix P P ℂ)) : trace (l.map fun d => U * d * Uᴴ).prod =
      trace (l.map fun d => d * (Uᴴ * U)).prod := by
    cases l with
    | nil => rfl
    | cons d l =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, mul_assoc,
        trace_mul_comm, mul_assoc, mul_assoc, h]
      simp only [mul_assoc]
  have he := h' (List.ofFn D)
  rwa [List.map_ofFn, List.map_ofFn] at he

variable {X I : Type*} [PseudoMetricSpace X] [Fintype I]

/-- The coupling of two neighbouring layers with real features `a`. -/
def coupling (β : ℝ) (a : I → C(X,ℝ)) (x y : X) : ℝ := Real.exp (β * ∑ i, a i x * a i y)

theorem continuous_coupling (β : ℝ) (a : I → C(X,ℝ)) :
    Continuous (fun z : X × X => coupling β a z.1 z.2) :=
  (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    ((a i).continuous.comp continuous_fst).mul ((a i).continuous.comp continuous_snd))).rexp

variable [CompactSpace X]

theorem coupling_posSemidef {β : ℝ} (hβ : 0 ≤ β) (a : I → C(X,ℝ)) {n : ℕ} (p : Fin n → X) :
    (Matrix.of fun i j => coupling β a (p i) (p j) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, Matrix.of_apply, coupling, star_trivial, mul_comm]
  · let L : C(X,ℝ) →L[ℝ] ℝ := ∑ i, x i • ContinuousMap.evalCLM ℝ (p i)
    have h := ReflectionKernel.nonneg hβ a L
    have hL (f : C(X,ℝ)) : L f = ∑ i, x i * f (p i) := by
      simp [L, sum_apply]
    rw [DotKernel.both_apply, hL] at h
    refine h.trans_eq ?_
    simp only [dotProduct, mulVec, star_trivial, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    refine (hL _).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact mul_comm _ _

theorem exists_factor {β : ℝ} (hβ : 0 ≤ β) (a : I → C(X,ℝ)) {n : ℕ} (p : Fin n → X)
    (w : Fin n → ℝ) : ∃ U : Matrix (Fin n) (Fin n) ℂ, ∀ i j,
      (Uᴴ * U) i j = ((√(w i) * coupling β a (p i) (p j) * √(w j) : ℝ) : ℂ) := by
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (coupling_posSemidef hβ a p).nonneg
  refine ⟨Matrix.of fun i j => ((V i j * √(w j) : ℝ) : ℂ), fun i j => ?_⟩
  have h := congrFun (congrFun hV i) j
  simp only [Matrix.of_apply, star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
    star_trivial] at h
  rw [h, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  ring

/-- One layer weight and the following coupling. -/
def layer (β : ℝ) (a : I → C(X,ℝ)) (w : X → ℂ) (x y : X) : ℂ := w x * (coupling β a x y : ℂ)

/-- The weight after folding, conjugated in the odd cells of length `L`. -/
def turned (w : X → ℂ) (L k : ℕ) (x : X) : ℂ := if Even (k / L) then w x else star (w x)

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- A ring of equal layers is dominated by the ring with alternating cells. -/
theorem norm_layer_le {β : ℝ} (hβ : 0 ≤ β) (a : I → C(X,ℝ)) {w : X → ℂ} (hw : Continuous w)
    {m L : ℕ} (hm : 0 < m) [NeZero (2 * m * L)] :
    ‖loop μ (2 * m * L) (fun _ => layer β a w)‖ ≤
      (loop μ (2 * m * L) (fun k => layer β a (turned w L k))).re := by
  have hc (v : X → ℂ) (hv : Continuous v) : Continuous (fun z : X × X => layer β a v z.1 z.2) :=
    (hv.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (continuous_coupling β a))
  have ht (k : ℕ) : Continuous (turned w L k) := by
    unfold turned
    split_ifs
    · exact hw
    · exact continuous_star.comp hw
  suffices h : ∃ c < 1, ‖loop μ (2 * m * L) (fun _ => layer β a w)‖ ≤
      (loop μ (2 * m * L) ((fun (_ : ℕ) k => layer β a (turned w L k)) c)).re by
    obtain ⟨_, -, h⟩ := h
    exact h
  refine exists_le_of_grid μ (fun _ => hc w hw) (fun _ k => hc _ (ht k)) fun n v p hv => ?_
  obtain ⟨U, hU⟩ := exists_factor hβ a p v
  let D (u : X → ℂ) : Matrix (Fin n) (Fin n) ℂ := diagonal (u ∘ p)
  have hD (u : ℕ → X → ℂ) : (∑ τ : Fin (2 * m * L) → Fin n, ((∏ r, v (τ r) : ℝ) : ℂ) *
      cycle (2 * m * L) (fun k => layer β a (u k)) (p ∘ τ)) =
      trace (List.ofFn fun k : Fin (2 * m * L) => U * D (u k) * Uᴴ).prod := by
    rw [sum_cycle hv, trace_sandwich]
    refine congrArg (fun l : List (Matrix _ _ ℂ) => trace l.prod) (congrArg List.ofFn
      (funext fun k => ?_))
    ext i j
    rw [Matrix.of_apply, diagonal_mul, hU]
    simp only [layer, Function.comp_apply]
    push_cast
    ring
  obtain ⟨c, -, h⟩ := trace_fold (L := L) hm (fun _ => U * D w * Uᴴ)
  refine ⟨0, one_pos, ?_⟩
  rw [hD (fun _ => w), hD (turned w L)]
  refine h.trans_eq (congrArg (fun l : List (Matrix _ _ ℂ) => (trace l.prod).re)
    (congrArg List.ofFn (funext fun k => ?_)))
  ext i j
  by_cases hk : Even ((k : ℕ) / L)
  · have he : turned w L k = w := funext fun x => ite_eq_left hk
    rw [he, Matrix.of_apply, fold, ite_eq_left hk]
  · have he : turned w L k = star w := funext fun x => ite_eq_right hk
    rw [he, Matrix.of_apply, fold, ite_eq_right hk, ← conjTranspose_apply, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, mul_assoc]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
