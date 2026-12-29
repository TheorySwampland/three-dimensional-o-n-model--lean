module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.First

/-! Place a fresh stress at a physical point. This is allowed
throughout the moving aperture, including the interior of the
transition annulus. A collision with an existing point is excluded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {m n : ℕ} {ι : Type*} {l : Filter ι} {U : Ultrafilter ι}
    {W : Probe} {x : Fin m → Site} {r d : ℝ} {y : Site}

theorem clear_cons (h : Walk.Clear n r W x) (hd : d ≤ r)
    (hy : ∀ k, 24*(d*n) < dist y (x k))
    (hw : DependsOn W {u | 3*(d*n) ≤ dist u y}) :
    Walk.Clear n d W (Fin.cons y x) := by
  have hm : d*n ≤ r*n := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
  constructor
  · intro a b hne
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ b => simpa only [Fin.cons_zero,Fin.cons_succ] using hy b
    | succ a =>
      cases b using Fin.cases with
      | zero => simpa only [Fin.cons_zero,Fin.cons_succ,dist_comm y] using hy a
      | succ b =>
        rw [Fin.cons_succ,Fin.cons_succ]
        exact lt_of_le_of_lt (by gcongr) (h.far (show a ≠ b from fun e => hne (e ▸ rfl)))
  intro k
  cases k using Fin.cases with
  | zero => exact hw
  | succ k =>
    rw [Fin.cons_succ]
    exact (h.away k).mono fun _ hu => (mul_le_mul_of_nonneg_left hm (by norm_num)).trans hu

theorem value_limit {N : ι → ℕ} {H : ι → Probe}
    {a : ι → Fin m → Site} {X : ι → Fin m → Probe}
    (hb : Current.BoundedTwist) (hn : Tendsto N (U : Filter ι) atTop)
    (hw : ∀ i, TestBound (H i) 1) (hp : ∀ k, Walk.Priced (U : Filter ι) N (fun i => X i k))
    (hr : 0 < r) (hu : r ≤ 1) (ha : ∀ᶠ i in (U : Filter ι), Walk.Clear (N i) r (H i) (a i)) :
    Tendsto (fun i => value (H i) (a i) (X i)) (U : Filter ι)
      (𝓝 (limUnder (U : Filter ι) (fun i => value (H i) (a i) (X i)))) := by
  obtain ⟨M,_,hm⟩ := Walk.uniform hb hn hw hp hr hu
  let f := fun i => value (H i) (a i) (X i)
  have hh : Set.Icc (-M) M ∈ U.map f := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [ha,hm] with i hi hj
    exact abs_le.mp (hj (a i) (a i) hi (fun _ => by rw [dist_self]; positivity))
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hh
  have he : Tendsto f (U : Filter ι) (𝓝 z) := hz
  rw [he.limUnder_eq]
  exact he

namespace Experiment

variable {Z : Experiment ι} {A B C : ℝ} {p e : ℕ} {s : Marks} {t : ℝ} {v : Point 2}

def free (Z : Experiment ι) (s : Marks) (t : ℝ) : Set (Point 2) :=
  Metric.ball Z.origin (90*Z.unit) \ Set.range (Z.site s t)

theorem open_free (Z : Experiment ι) (s : Marks) (t : ℝ) : IsOpen (Z.free s t) :=
  Metric.isOpen_ball.sdiff (Set.finite_range _).isClosed

def inlet (Z : Experiment ι) (s : Marks) (t : ℝ) (v : Point 2) (i : ι) : Fin (s.length+2+1) → Site :=
  Fin.cons (grid (Z.N i) v) (Z.centers s t i)

def fresh (Z : Experiment ι) (s : Marks) (j : Fin 3) (i : ι) : Fin (s.length+2+1) → Probe :=
  Fin.cons (Z.T j i) (Z.letters s i)

def field (Z : Experiment ι) (U : Ultrafilter ι) (s : Marks) (t : ℝ)
    (j : Fin 3) (v : Point 2) :=
  limUnder (U : Filter ι) (fun i => value (Z.W i) (Z.inlet s t v i) (Z.fresh s j i))

theorem Fits.fresh_price (h : Z.Fits l p e A B C) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (s : Marks) (j : Fin 3) (k : Fin (s.length+2+1)) :
    Walk.Priced l Z.N (fun i => Z.fresh s j i k) := by
  cases k using Fin.cases with
  | zero => exact ⟨3,C,hc,h.stress _⟩
  | succ k =>
    simp only [fresh,Fin.cons_succ]
    exact h.priced ha hb hc _ _

theorem Fits.inlet_limit (h : Z.Fits l p e A B C) (s : Marks) (t : ℝ)
    (v : Point 2) (k : Fin (s.length+2+1)) :
    Tendsto (fun i => scale (Z.N i) (Z.inlet s t v i k)) l
      (𝓝 ((Fin.cons v (Z.site s t) : Fin (s.length+2+1) → Point 2) k)) := by
  cases k using Fin.cases with
  | zero => exact scale_grid h.grows _
  | succ k =>
    simp only [inlet,Fin.cons_succ]
    exact h.placed _ _ _

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
