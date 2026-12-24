module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Split
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Wall
import Mathlib.Tactic.Linarith

/-! The four columns of ising-ii/center.md, lines 20–27, on one set of
layers. The couplings are switched off outside an interval of layers. A
rotation is inserted between two marked layers which carry fields along the
same axis, center-plane/tilt-cost.md, lines 38–47 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange indicator)
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {B E : Type} [Fintype B] [Fintype E] (u v : E → B)


def source (h : ℕ) : (Fin (h + 1) × E) ⊕ (Fin h × B) → Fin (h + 1) × B :=
  Sum.elim (fun e => (e.1, u e.2)) fun e => (e.1.castSucc, e.2)

def sink (h : ℕ) : (Fin (h + 1) × E) ⊕ (Fin h × B) → Fin (h + 1) × B :=
  Sum.elim (fun e => (e.1, v e.2)) fun e => (e.1.succ, e.2)

/-- The coupling inside layer `l` of the column on the layers `p` to `r`. -/
def within (β : ℝ) (p r l : ℕ) : ℝ := if p ≤ l ∧ l ≤ r then β else 0

/-- The coupling between the layers `l` and `l+1`. -/
def across (β : ℝ) (p r l : ℕ) : ℝ := if p ≤ l ∧ l < r then β else 0

def active (h : ℕ) (β : ℝ) (p r : ℕ) : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ :=
  Sum.elim (fun e => within β p r e.1) fun e => across β p r e.1

def rotation (h : ℕ) (a : ℝ) (m n : ℕ) : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ :=
  Sum.elim (fun _ => 0) fun e => across a m (m + n) e.1

def layer (B : Type) [Fintype B] (h l : ℕ) : Finset (Fin (h + 1) × B) :=
  Finset.univ.filter fun x => (x.1 : ℕ) = l

/-- The sum of one coordinate over a layer. -/
def height (i : Fin N) (x : B → Spin N) : ℝ := ∑ b, (x b).val i

theorem continuous_height (i : Fin N) : Continuous (height (B := B) i) :=
  continuous_finsetSum _ fun b _ => (EuclideanSpace.proj i).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply b))

theorem projection_layer [DecidableEq B] (h l : ℕ) (i : Fin N) (σ : Fin (h + 1) × B → Spin N) :
    projection (indicator (layer B h l)) i σ =
      ∑ k : Fin (h + 1), (if (k : ℕ) = l then 1 else 0) * height i (Function.curry σ k) := by
  simp only [projection, indicator, layer, Finset.mem_filter, Finset.mem_univ, true_and,
    Fintype.sum_prod_type, height, Function.curry, Finset.mul_sum]

/-- The weight of one layer. -/
def layerWeight (β : ℝ) (i : Fin N) (p r m n : ℕ) (t s : ℝ) (l : ℕ) : C(B → Spin N, ℝ) :=
  ⟨fun x => Real.exp (within β p r l * lateral u v x +
      ((if l = m then t else 0) + if l = m + n then s else 0) * height i x),
    ((continuous_const.mul (continuous_lateral u v)).add
      (continuous_const.mul (continuous_height i))).rexp⟩

def linkWeight (β : ℝ) (p r l : ℕ) : C((B → Spin N) × (B → Spin N), ℝ) :=
  ⟨fun z => Real.exp (across β p r l * ∑ b, ⟪(z.1 b).val, (z.2 b).val⟫_ℝ),
    (continuous_const.mul (continuous_finsetSum _ fun b _ =>
      ((continuous_subtypeVal.comp ((continuous_apply b).comp continuous_fst)).inner
        (continuous_subtypeVal.comp ((continuous_apply b).comp continuous_snd))))).rexp⟩

def rotatedLink (i j : Fin N) (β : ℝ) (p r : ℕ) (a : ℝ) (m n l : ℕ) :
    C((B → Spin N) × (B → Spin N), ℂ) :=
  ⟨fun z => Complex.exp (across β p r l * vertical i j (across a m (m + n) l) z.1 z.2),
    (continuous_const.mul (continuous_vertical i j _)).cexp⟩

variable {β : ℝ} {p r m n h : ℕ} {t s a : ℝ}

/-- The energy of the column with the two surface fields. -/
def energy [DecidableEq B] (h : ℕ) (β : ℝ) (p r m n : ℕ) (i : Fin N) (t s : ℝ) :
    (Fin (h + 1) × B → Spin N) → ℝ :=
  LayerBridge.Capacity.field (source u h) (sink v h) (active h β p r) i (indicator (layer B h m))
    (indicator (layer B h (m + n))) t s 0

variable [DecidableEq B]

theorem exp_energy (σ : Fin (h + 1) × B → Spin N) :
    Complex.exp (twist (source u h) (sink v h) (active h β p r) i j (rotation h a m n) σ) *
      (Real.exp (energy u v h β p r m n i t s σ) : ℂ) =
      (∏ k : Fin (h + 1), (layerWeight u v β i p r m n t s (0 + k) (Function.curry σ k) : ℂ)) *
        ∏ k : Fin h, rotatedLink i j β p r a m n (0 + k)
          (Function.curry σ k.castSucc, Function.curry σ k.succ) := by
  have h1 : (energy u v h β p r m n i t s σ : ℝ) =
      exchange (source u h) (sink v h) (active h β p r) σ +
        ∑ k : Fin (h + 1), ((if (k : ℕ) = m then t else 0) + if (k : ℕ) = m + n then s else 0) *
          height i (Function.curry σ k) := by
    unfold energy LayerBridge.Capacity.field
    rw [projection_layer, projection_layer, Finset.mul_sum, Finset.mul_sum, add_assoc,
      ← Finset.sum_add_distrib, Pi.zero_apply, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split <;> split <;> ring
  have h2 := total_eq (i := i) (j := j) (source u h) (sink v h) (active h β p r)
    (rotation h a m n) σ
  have h3 : total i j (source u h) (sink v h) (active h β p r) (rotation h a m n) σ =
      (∑ k : Fin (h + 1), ((within β p r k * lateral u v (Function.curry σ k) : ℝ) : ℂ)) +
        ∑ k : Fin h, (across β p r k : ℂ) * vertical i j (across a m (m + n) k)
          (Function.curry σ k.castSucc) (Function.curry σ k.succ) := by
    simp only [total, Fintype.sum_sum_type, Fintype.sum_prod_type, source, sink, active, rotation,
      Sum.elim_inl, Sum.elim_inr, edge_zero, lateral, vertical, Function.curry]
    push_cast
    simp only [Finset.mul_sum]
  have h4 : (∏ k : Fin (h + 1), (layerWeight u v β i p r m n t s (0 + k)
      (Function.curry σ k) : ℂ)) = Complex.exp (∑ k : Fin (h + 1),
        (((within β p r k * lateral u v (Function.curry σ k) : ℝ) : ℂ) +
          ((((if (k : ℕ) = m then t else 0) + if (k : ℕ) = m + n then s else 0) *
            height i (Function.curry σ k) : ℝ) : ℂ))) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [zero_add, ← Complex.ofReal_add, ← Complex.ofReal_exp]
    rfl
  have h5 : (∏ k : Fin h, rotatedLink i j β p r a m n (0 + k)
      (Function.curry σ k.castSucc, Function.curry σ k.succ)) = Complex.exp (∑ k : Fin h,
        (across β p r k : ℂ) * vertical i j (across a m (m + n) k)
          (Function.curry σ k.castSucc) (Function.curry σ k.succ)) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [zero_add]
    rfl
  rw [Complex.ofReal_exp, ← Complex.exp_add, h1, Complex.ofReal_add, ← add_assoc, ← h2, h3, h4, h5,
    ← Complex.exp_add]
  congr 1
  rw [Finset.sum_add_distrib, Complex.ofReal_sum]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
