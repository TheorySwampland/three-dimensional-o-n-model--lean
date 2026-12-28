module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Mild
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Solver
import Mathlib.Tactic.Positivity

/-! Two-layer nonlinear updates assembled as one sequence-valued
series. Subexponential growth in prescribed degrees passes to the
local sources, even on arbitrarily long windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory

open Asymptotics Green Resolvent Real Filter Finset
open scoped Topology

section
open FormalMultilinearSeries

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]

def atLayer (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (i : ℤ) :
    Sequence H →L[ℝ] H := BoundedContinuousFunction.evalCLM ℝ i

def pair (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (i : ℤ) :
    Sequence H →L[ℝ] H × H := (atLayer H i).prod (atLayer H (i+1))

def layer (p : FormalMultilinearSeries ℝ X (Sequence H)) (i : ℤ) :=
  (atLayer H i).compFormalMultilinearSeries p

def adjacent (p : FormalMultilinearSeries ℝ X (Sequence H)) (i : ℤ) :=
  (pair H i).compFormalMultilinearSeries p

theorem layer_apply (p : FormalMultilinearSeries ℝ X (Sequence H)) (i : ℤ)
    (k : ℕ) (v : Fin k → X) : layer p i k v = p k v i := rfl

theorem adjacent_apply (p : FormalMultilinearSeries ℝ X (Sequence H)) (i : ℤ)
    (k : ℕ) (v : Fin k → X) : adjacent p i k v = (p k v i,p k v (i+1)) := rfl

variable {n : ℕ} {q : ℤ → FormalMultilinearSeries ℝ (H × H) G}

/-- Aggregate a collection of two-layer update series on one
finite segment. The nonlinear updates may vary from layer to layer. -/
def rows (n : ℕ) (q : ℤ → FormalMultilinearSeries ℝ (H × H) G) :
    FormalMultilinearSeries ℝ (Sequence H) (Sequence G) :=
  fun k => ∑ i ∈ interval n, (Resolvent.singleton G i).compContinuousMultilinearMap
    ((q i).compContinuousLinearMap (pair H i) k)

theorem rows_apply (n : ℕ) (q : ℤ → FormalMultilinearSeries ℝ (H × H) G)
    (i : ℤ) (k : ℕ) (v : Fin k → Sequence H) :
    rows n q k v i = if i.natAbs ≤ n then q i k (pair H i ∘ v) else 0 := by
  rw [rows,_root_.sum_apply]
  change atLayer G i (∑ j ∈ interval n,
    (Resolvent.singleton G j).compContinuousMultilinearMap
      ((q j).compContinuousLinearMap (pair H j) k) v) = _
  rw [map_sum]
  change ∑ j ∈ interval n, (if i = j then q j k (pair H j ∘ v) else 0) = _
  rw [sum_ite_eq]
  simp only [member]

theorem rows_zero {k : ℕ} (h : ∀ i, q i k = 0) (n : ℕ) : rows n q k = 0 := by
  ext v i
  rw [rows_apply,h i]
  simp

theorem rows_comp (p : FormalMultilinearSeries ℝ X (Sequence H)) (i : ℤ) (k : ℕ) :
    layer ((rows n q).comp p) i k =
      if i.natAbs ≤ n then (q i).comp (adjacent p i) k else 0 := by
  ext v
  rw [layer_apply]
  change atLayer G i ((rows n q).comp p k v) = _
  by_cases hi : i.natAbs ≤ n
  · rw [ite_eq_left hi]
    simp only [FormalMultilinearSeries.comp,_root_.sum_apply,map_sum,
      compAlongComposition_apply]
    refine sum_congr rfl fun c _ => ?_
    exact (rows_apply n q i c.length (p.applyComposition c v)).trans (ite_eq_left hi)
  rw [ite_eq_right hi]
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,map_sum,
    compAlongComposition_apply,_root_.zero_apply]
  exact sum_eq_zero fun c _ =>
    (rows_apply n q i c.length (p.applyComposition c v)).trans (ite_eq_right hi)

variable {ι : Type*}

theorem layer_jet (p : ι → FormalMultilinearSeries ℝ X (Sequence H)) (m : ℕ)
    (y : ι → X) (s : ι) (i : ι → ℤ) :
    jet (fun t => layer (p t) (i t)) m y s = jet p m y s (i s) :=
  observe_jet (fun t => atLayer H (i t)) p m y s

theorem adjacent_jet (p : ι → FormalMultilinearSeries ℝ X (Sequence H)) (m : ℕ)
    (y : ι → X) (s : ι) (i : ι → ℤ) :
    jet (fun t => adjacent (p t) (i t)) m y s = (jet p m y s (i s),jet p m y s (i s+1)) :=
  observe_jet (fun t => pair H (i t)) p m y s

end


variable {ι E F H G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι}

/-- Subexponential bounds for individual coefficients. There is no
uniformity requirement in the degree. -/
def Growth (l : Filter ι) (p : ι → ℤ → FormalMultilinearSeries ℝ E F) : Prop :=
  ∀ k, Mild l (fun s i => p s i k)

variable {b : ι → ℤ → FormalMultilinearSeries ℝ X E}
    {c : ι → ℤ → FormalMultilinearSeries ℝ E F}

theorem Growth.comp (hb : Growth l b) (hc : Growth l c) :
    Growth l (fun s i => (c s i).comp (b s i)) := by
  intro k
  apply mild_sum (z := fun (d : Composition k) s i => (c s i).compAlongComposition (b s i) d) (S := univ)
  intro d _
  have ht := mild_prod (z := fun j s i => ‖b s i (d.blocksFun j)‖) (S := univ)
    (fun j _ => (hb _).norm)
  exact ((hc d.length).norm.mul ht).mono
    (Eventually.of_forall fun s i => (c s i).compAlongComposition_norm (b s i) d)

theorem Growth.moving {i : ι → ℤ} {D : ℝ} {a : ι → ℝ}
    (hb : Growth l b) (ha : PositiveScale l a) (hD : 0 ≤ D)
    (hi : ∀ᶠ s in l, ((i s).natAbs:ℝ) ≤ D * window a s) :
    Controlled l a (fun s => b s (i s)) := fun k => (hb k).moving ha hD hi

theorem Growth.fixed (hb : Growth l b) (i : ℤ) :
    BoundedCoeff l (fun s => b s i) := fun k => (hb k).fixed i

variable {q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G}
    {p : ι → FormalMultilinearSeries ℝ X (Sequence H)}

theorem adjacent_bound (p : FormalMultilinearSeries ℝ X (Sequence H))
    (i : ℤ) (k : ℕ) :
    ‖adjacent p i k‖ ≤ ‖layer p i k‖ + ‖layer p (i+1) k‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [adjacent_apply,Prod.norm_def,add_mul]
  exact max_le (((layer p i k).le_opNorm v).trans (le_add_of_nonneg_right (by positivity)))
    (((layer p (i+1) k).le_opNorm v).trans (le_add_of_nonneg_left (by positivity)))

theorem Growth.adjacent (hp : Growth l (fun s => layer (p s))) :
    Growth l (fun s => Trajectory.adjacent (p s)) := by
  intro k
  exact ((hp k).norm.add (hp k).norm.next).mono
    (Eventually.of_forall fun s i => adjacent_bound (p s) i k)

/-- A local nonlinear source loses only an arbitrarily small amount
of exponential decay. The truncation window can vary freely. -/
theorem Growth.source (hp : Growth l (fun s => layer (p s))) (hq : Growth l q)
    (n : ι → ℕ) :
    Growth l (fun s => layer ((rows (n s) (q s)).comp (p s))) := by
  intro k
  have hc := hp.adjacent.comp hq k
  apply hc.norm.mono
  filter_upwards with s
  intro i
  rw [rows_comp]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory
