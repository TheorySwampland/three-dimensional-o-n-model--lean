module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Comparison
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Generate the formal equations and the admissible end errors
from a single linear source solver and a central lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

open FormalMultilinearSeries

variable {ι E F G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {a : ι → ℝ}
    {b : ι → FormalMultilinearSeries ℝ E F} {q : ι → FormalMultilinearSeries ℝ F Y}
    {A : ι → Y →L[ℝ] F} {L : ι → F →L[ℝ] G} {T : ι → Y →L[ℝ] G} {m : ℕ}

def observe (L : ι → F →L[ℝ] G) (b : ι → FormalMultilinearSeries ℝ E F)
    (s : ι) := (L s).compFormalMultilinearSeries (b s)

theorem observe_jet (L : ι → F →L[ℝ] G) (b : ι → FormalMultilinearSeries ℝ E F)
    (k : ℕ) (y : ι → E) (s : ι) :
    jet (observe L b) k y s = L s (jet b k y s) := by
  simp only [jet_eq_sum, term, map_sum, observe,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem Controlled.observe (h : Controlled l a b) (hL : Slow l a L) :
    Controlled l a (Green.observe L b) := by
  intro i δ hd
  exact (IsBigO.of_norm_le (fun s => (L s).norm_compContinuousMultilinearMap_le
    (b s i))).trans (hL.norm.mul (h i).norm δ hd)

theorem observe_comp (b : FormalMultilinearSeries ℝ E F)
    (q : FormalMultilinearSeries ℝ F Y) (T : Y →L[ℝ] G) (i : ℕ) :
    (T.compFormalMultilinearSeries q).comp b i =
      T.compContinuousMultilinearMap (q.comp b i) := by
  ext x
  simp only [FormalMultilinearSeries.comp, sum_apply, compAlongComposition_apply,
    ContinuousLinearMap.compFormalMultilinearSeries_apply',
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, map_sum]

/-- A source solver A reproduces the tested row T, up to the true
ends of the window. The center lift b has no interior source. -/
structure Solver (l : Filter ι) (a : ι → ℝ) (m : ℕ)
    (b : ι → FormalMultilinearSeries ℝ E F)
    (A : ι → Y →L[ℝ] F) (L : ι → F →L[ℝ] G) (T : ι → Y →L[ℝ] G) : Prop where
  center : ∀ s, b s 0 = 0
  lift : Controlled l a b
  inverse : Slow l a A
  test : Slow l a T
  start : ∀ i ∈ range (m+1), (fun s => observe L b s i) =O[l] rate a (m+1)
  right : (fun s => T s - (L s).comp (A s)) =O[l] rate a (m+1)

def solution (b : ι → FormalMultilinearSeries ℝ E F) (q : ι → FormalMultilinearSeries ℝ F Y)
    (A : ι → Y →L[ℝ] F) (s : ι) : FormalMultilinearSeries ℝ E F :=
  solve (b s) (q s) (A s)

theorem source_identity (b : FormalMultilinearSeries ℝ E F) (q : FormalMultilinearSeries ℝ F Y)
    (A : Y →L[ℝ] F) (L : F →L[ℝ] G) (T : Y →L[ℝ] G) (hq : q 1 = 0) (i : ℕ) :
    (T.compFormalMultilinearSeries q).comp (solve b q A) i -
      L.compContinuousMultilinearMap (solve b q A i) =
    (T - L.comp A).compContinuousMultilinearMap (q.comp (solve b q A) i) -
      L.compContinuousMultilinearMap (b i) := by
  let p : FormalMultilinearSeries ℝ E F := solve b q A
  have hp : p i = b i + A.compContinuousMultilinearMap (q.comp p i) := solve_eq hq b A i
  change (T.compFormalMultilinearSeries q).comp p i - L.compContinuousMultilinearMap (p i) =
    (T - L.comp A).compContinuousMultilinearMap (q.comp p i) -
      L.compContinuousMultilinearMap (b i)
  rw [observe_comp, hp]
  ext x
  simp only [_root_.sub_apply, _root_.add_apply, map_add,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.comp_apply]
  abel

theorem Solver.formal (h : Solver l a m b A L T) (ha : PositiveScale l a)
    (hf : Controlled l a q) (hq : ∀ s, q s 1 = 0) (i : ℕ) (hi : i ∈ range (m+1)) :
    (fun s => (observe T q s).comp (solution b q A s) i -
      observe L (solution b q A) s i) =O[l] rate a (m+1/2) := by
  have hc : Controlled l a (solution b q A) := controlled ha h.lift hf h.inverse
  have hp := hc.comp hf ha i
  have hh := h.right.norm_left.mul (hp (1/2) (by norm_num)).norm_left
  have ht : (fun s => (T s - (L s).comp (A s)).compContinuousMultilinearMap
      ((q s).comp (solution b q A s) i)) =O[l] rate a (m+1/2) := by
    refine (IsBigO.of_norm_le (fun s => (T s - (L s).comp (A s)).norm_compContinuousMultilinearMap_le
      ((q s).comp (solution b q A s) i))).trans (hh.congr_right ?_)
    intro s
    rw [rate_mul]
    exact congrArg (fun x => rate a x s) (by ring)
  exact (ht.sub ((h.start i hi).trans (rate_mono ha (by linarith)))).congr_left
    (fun s => (source_identity (b s) (q s) (A s) (L s) (T s) (hq s) i).symm)

variable {x : ι → F} {y : ι → E} {d r : ι → ℝ} {n : ℕ}

/-- The recursively chosen family supplies the entire formal half of
the nonlinear comparison. The actual and tested linearized rows need
only be identified before the last reading. -/
def Solver.equation (h : Solver l a m b A L T) (ha : PositiveScale l a)
    (hf : Controlled l a q) (h₀ : ∀ s, q s 0 = 0) (h₁ : ∀ s, q s 1 = 0)
    (hn : m ≤ n) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s) (hx : Input l a x)
    (hd : (fun s => x s - jet (solution b q A) m y s) =O[l] d)
    (hu : (fun s => L s (x s) - T s (jet q n x s)) =O[l] rate a (m+1/2))
    (hr : r =O[l] fun s => L s (x s - jet (solution b q A) m y s)) :
    Equation E F G l a m d r where
  y := y
  x := x
  u s := L s (x s)
  p := solution b q A
  q := observe T q
  w := observe L (solution b q A)
  n := n
  large := hn
  letter := hy
  initial s := centered (h₀ s) (h.center s) _
  scale := hx
  previous := controlled ha h.lift hf h.inverse
  update := hf.observe h.test
  error := hd
  actual := hu.congr_left (fun s => by rw [observe_jet])
  formal := h.formal ha hf h₁
  test := by
    refine hr.congr_right fun s => ?_
    rw [residual,observe_jet,map_sub,observe,
      ContinuousLinearMap.compFormalMultilinearSeries_apply',h₁,_root_.zero_apply,
      map_zero,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
