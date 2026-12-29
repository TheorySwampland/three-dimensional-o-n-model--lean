module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Experiment

/-! At every fixed separated word there is a single positive
margin for all its sites. This margin may shrink with the word.
Only the packing estimate requires radii varying within the word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology
open Delete.Exterior.Packing renaming sites → insertionSites
open Stress.Fixed renaming Observable → Probe

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {W : ι → Probe} {m : ℕ}
    {o v : Point 2} {r t : ℝ} {x : ι → Fin (m+2) → Site}
    {S : Finset (Point 2)} {e : Fin m ≃ ↥S}

theorem margin (hn : Tendsto N l atTop) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : |t| ≤ r) (hS : ∀ y ∈ S, y ∈ shell) (hv : 100*r ≤ dist o v)
    (hl : ∀ y z, r/2 * dist y z ≤ dist (travel o r t y) (travel o r t z))
    (hw : Away l N W o v r)
    (hx : ∀ k, Tendsto (fun i => scale (N i) (x i k)) l (𝓝 (location e o v r t k))) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ᶠ i in l, Walk.Clear (N i) δ (W i) (x i) := by
  let y := location e o v r t
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (aperture e r)
    (Finset.univ_nonempty)
  let δ := aperture e r k / 4
  obtain ⟨h₁,h₂⟩ := aperture_bound hr e k
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ r := by unfold δ; linarith
  have hy (j) : dist (y j) o ≤ 76*r ∨ y j = v := by
    cases j using Fin.cases with
    | zero => exact Or.inl (near_origin hr ht o (y := 0) (by simp))
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Or.inr rfl
      | succ j => exact Or.inl (near_origin hr ht o (hS _ (e j).property).2.le)
  have hgap : Pairwise fun i j => 24*δ < dist (y i) (y j) := by
    intro i j hij
    refine lt_of_lt_of_le ?_ (separated hr ht e hS hv hl hij).le
    unfold δ
    linarith only [h₁,hk i (Finset.mem_univ _),hk j (Finset.mem_univ _)]
  have hp : ∀ᶠ i in l, Pairwise fun a b => 24*δ <
      dist (scale (N i) (x i a)) (scale (N i) (x i b)) := by
    unfold Pairwise
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact .of_forall fun _ he => (he hab).elim
    exact (((hx a).dist (hx b)).eventually_const_lt (hgap hab)).mono fun _ hi _ => hi
  refine ⟨δ,hd,hu.trans hr',?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hw,hp,
    eventually_all.mpr fun j => (hx j).eventually (Metric.ball_mem_nhds _ hr)] with i hi he hs ha
  have hN : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  constructor
  · intro a b hab
    rw [← mul_assoc,← lt_div_iff₀ hN]
    exact (hs hab).trans_le (scale_dist ..)
  intro j
  apply he.mono
  intro u hg
  have hdist : dist (scale (N i) (x i j)) (y j) < r := Metric.mem_ball.mp (ha j)
  change 3*(δ*N i) ≤ dist u (x i j)
  rw [← mul_assoc,← le_div_iff₀ hN]
  refine le_trans ?_ (scale_dist ..)
  rcases hy j with hy' | hy'
  · linarith only [hr,hu,hdist,hy',hg.1,
      dist_triangle (scale (N i) u) (scale (N i) (x i j)) o,
      dist_triangle (scale (N i) (x i j)) (y j) o]
  rw [hy'] at hdist
  linarith only [hr,hu,hdist,hg.2,dist_triangle (scale (N i) u) (scale (N i) (x i j)) v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
