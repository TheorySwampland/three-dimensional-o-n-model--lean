module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Series

/-! An all-degree triangular recursion for the formal response after
solving the first variation, with no hypothesis of analytic convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

open FormalMultilinearSeries

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p p' w : FormalMultilinearSeries ℝ E F} {q : FormalMultilinearSeries ℝ F G}
    {A : G →L[ℝ] F} {n : ℕ}

/-- Once the linear contribution is moved to the inverse, the source
of degree n involves only previously constructed degrees. -/
theorem triangular (hq : q 1 = 0) (h : ∀ i < n, p i = p' i) :
    q.comp p n = q.comp p' n := by
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c.length = 1
  · have hz : q c.length = 0 := by rw [hc,hq]
    ext v
    simp only [compAlongComposition_apply, hz, _root_.zero_apply]
  have hl (j) : c.blocksFun j < n := by
    have hn : 0 < n := lt_of_lt_of_le (zero_lt_one.trans_le (c.one_le_blocksFun j))
      (c.blocksFun_le j)
    exact (Composition.ne_single_iff hn).mp
      (fun he => hc ((Composition.eq_single_iff_length hn).mp he)) j
  ext v
  rw [compAlongComposition_apply, compAlongComposition_apply]
  apply congrArg
  ext j
  simp only [applyComposition, h _ (hl j)]

/-- One recursive choice of all degrees. w is the prescribed response
to the central letter displacement, A the fixed linear source solver. -/
def solve (w : FormalMultilinearSeries ℝ E F) (q : FormalMultilinearSeries ℝ F G)
    (A : G →L[ℝ] F) (n : ℕ) : E [×n]→L[ℝ] F :=
  w n + A.compContinuousMultilinearMap
    (q.comp (fun i => if _h : i < n then solve w q A i else 0) n)
termination_by n
decreasing_by exact _h

theorem solve_eq (hq : q 1 = 0) (w : FormalMultilinearSeries ℝ E F)
    (A : G →L[ℝ] F) (n : ℕ) :
    solve w q A n = w n + A.compContinuousMultilinearMap (q.comp (solve w q A) n) := by
  conv_lhs => rw [solve]
  refine congrArg (fun v => w n + A.compContinuousMultilinearMap v) ?_
  apply triangular hq
  intro i hi
  exact dite_eq_left hi

theorem unique (hq : q 1 = 0)
    (he : ∀ n, p n = w n + A.compContinuousMultilinearMap (q.comp p n)) :
    p = solve w q A := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [he i, solve_eq hq, triangular hq ih]

theorem centered (h₀ : q 0 = 0) (hw : w 0 = 0) (A : G →L[ℝ] F) :
    solve w q A 0 = 0 := by
  have hz (p : FormalMultilinearSeries ℝ E F) : q.comp p 0 = 0 := by
    apply sum_eq_zero
    intro c _
    have hc : c.length = 0 := Nat.eq_zero_of_le_zero c.length_le
    have hh : q c.length = 0 := by rw [hc,h₀]
    ext v
    rw [compAlongComposition_apply, hh]
    rfl
  let p : FormalMultilinearSeries ℝ E F := fun i =>
    if _h : i < 0 then solve w q A i else 0
  rw [solve, hw, zero_add]
  change A.compContinuousMultilinearMap (q.comp p 0) = 0
  rw [hz p]
  ext v
  exact map_zero A

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {b : ι → FormalMultilinearSeries ℝ E F} {f : ι → FormalMultilinearSeries ℝ F G}
    {D : ι → G →L[ℝ] F}

/-- At every fixed degree the recursively chosen expansion has
arbitrarily small exponential growth. The choice of coefficient is
independent of all later truncations. -/
theorem controlled (ha : PositiveScale l a) (hb : Controlled l a b)
    (hf : Controlled l a f) (hd : Slow l a D) :
    Controlled l a (fun s => solve (b s) (f s) (D s)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let U (s : ι) : FormalMultilinearSeries ℝ E F := fun k =>
      if h : k < j then solve (b s) (f s) (D s) k else 0
    have hu : Controlled l a U := by
      intro k
      by_cases h : k < j
      · simpa only [U, dite_eq_left h] using ih k h
      · simp only [U, dite_eq_right h]
        exact fun _ _ => isBigO_zero _ _
    have hc := hd.norm.mul ((hu.comp hf ha) j).norm
    intro δ hδ
    have hh : (fun s => (D s).compContinuousMultilinearMap ((f s).comp (U s) j)) =O[l]
        rate a (-δ) := (IsBigO.of_norm_le (fun s =>
          (D s).norm_compContinuousMultilinearMap_le _)).trans (hc δ hδ)
    exact ((hb j δ hδ).add hh).congr_left fun _ => (solve.eq_def ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
