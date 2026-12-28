module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Board
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth windows reaching the edge of the open cube

Shrink the entire cube about its center before taking a finite cover.
Every point then lies within three window radii of an interior center,
even when the original point is arbitrarily close to a face.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical QFTInfra.Foundation Metric

structure Cover (ι : Type) (r : ℝ) where
  point : ι → Point 2
  tag : Point 2 → ι
  test : ι → RealTest
  positive : 0 < r
  near : ∀ x ∈ cube, dist x (point (tag x)) ≤ 3*r
  inside : ∀ i, closedBall (point i) r ⊆ cube
  support : ∀ i, tsupport ⇑(test i) ⊆ closedBall (point i) r
  core : ∀ i, ∀ x ∈ closedBall (point i) (r/2), test i x = 1
  bound : ∀ i x, test i x ∈ Set.Icc (0:ℝ) 1

variable {ι : Type} {r : ℝ}

theorem exists_cover (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Cover ι r) := by
  classical
  let q := 1-2*r
  have hq : 0 ≤ q := by unfold q; linarith only [hr']
  let p (x : Point 2) := q • (x-center) + center
  have hmem (x : Point 2) (hx : x ∈ cube) : p x ∈ closedBall center q := by
    unfold p
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hq, ← dist_eq_norm]
    exact mul_le_of_le_one_right hq (mem_ball.mp (cube_eq_ball ▸ hx)).le
  have hdist (x : Point 2) (hx : x ∈ cube) : dist x (p x) ≤ 2*r := by
    have he : x - p x = (2*r) • (x-center) := by
      unfold p q
      rw [sub_smul,one_smul]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*r),
      ← dist_eq_norm]
    exact mul_le_of_le_one_right (by positivity) (mem_ball.mp (cube_eq_ball ▸ hx)).le
  obtain ⟨T,hT,hfin,hcov⟩ := (isCompact_closedBall center q).finite_cover_balls hr
  let I := ↥hfin.toFinset
  have hh (x : Point 2) (hx : x ∈ cube) : ∃ i : I, dist x i.val ≤ 3*r := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov (hmem x hx))
    refine ⟨⟨y,hfin.mem_toFinset.mpr hy⟩,(dist_triangle x (p x) y).trans ?_⟩
    linarith only [hdist x hx,mem_ball.mp hxy]
  have hn : center ∈ cube := cube_eq_ball.symm ▸ mem_ball_self zero_lt_one
  let tag (x : Point 2) : I := if hx : x ∈ cube then (hh x hx).choose else (hh center hn).choose
  let b (i : I) : ContDiffBump i.val := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (i : I) : RealTest := (b i).hasCompactSupport.toSchwartzMap (b i).contDiff
  refine ⟨I,inferInstance,⟨⟨Subtype.val,tag,f,hr,?_,?_,?_,?_,?_⟩⟩⟩
  · intro x hx
    rw [show tag x = (hh x hx).choose from dite_eq_left hx]
    exact (hh x hx).choose_spec
  · intro i x hx
    rw [cube_eq_ball, mem_ball]
    have hi := mem_closedBall.mp (hT (hfin.mem_toFinset.mp i.property))
    apply (dist_triangle x i.val center).trans_lt
    unfold q at hi
    linarith only [hi,mem_closedBall.mp hx,hr]
  · exact fun i => (b i).tsupport_eq.subset
  · exact fun i x hx => (b i).one_of_mem_closedBall hx
  exact fun i x => ⟨(b i).nonneg' x,(b i).le_one⟩

namespace Cover

variable (T : Cover ι r)

theorem supported (i : ι) {x : Point 2} (hx : T.test i x ≠ 0) : x ∈ cube :=
  T.inside i (T.support i (subset_tsupport _ hx))

theorem close {x y : Point 2} (hx : x ∈ cube) (hy : T.test (T.tag x) y ≠ 0) :
    dist x y ≤ 4*r := by
  have hh := mem_closedBall.mp (T.support _ (subset_tsupport _ hy))
  linarith only [T.near x hx,hh,dist_triangle_right x y (T.point (T.tag x))]

end Cover

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
end
