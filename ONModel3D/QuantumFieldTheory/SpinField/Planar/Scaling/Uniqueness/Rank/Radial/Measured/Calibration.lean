module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Reading

/-! Read a finite template table on the original lattice, without
projecting the lattice data. Near its base law the matrix stays
invertible and every entry has the quadratic tail tolerance of
the two preparations. The lower bound is independent of the mesh
and of the nearby law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured

open Critical MeasureTheory Filter Set
open NonGaussian (betaChi)
open Thermal
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Projection (Table combine grid readingAt)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : ℝ}

def Accurate (A : Matrix κ κ ℝ) (c ε : ℝ) : Prop :=
  c < |A.det| ∧ ∀ i j, |A i j - (if i = j then 1 else 0)| < ε*ε

theorem accurate_near {A : Matrix κ κ ℝ} {c : ℝ} (h : Accurate A c ε) :
    ∀ᶠ B in 𝓝 A, Accurate B c ε := by
  have hd : Continuous (fun B : Matrix κ κ ℝ => |B.det|) := continuous_id.matrix_det.abs
  refine (hd.continuousAt.eventually (lt_mem_nhds h.1)).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  have he : Continuous (fun B : Matrix κ κ ℝ => |B i j - (if i = j then 1 else 0)|) :=
    ((continuous_apply_apply i j).sub continuous_const).abs
  exact he.continuousAt.eventually (gt_mem_nhds (h.2 i j))

def lattice (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (r : κ → Projection.Row) (a : Spacing) : Matrix κ κ ℝ :=
  Matrix.of fun i j => readingAt (grid ν S p a) 0 (r i) (r j)

include hν hS hp
omit [Fintype κ] [DecidableEq κ] in
theorem lattice_limit (r : κ → Projection.Row) {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val)) :
    Tendsto (fun j => lattice ν S p r (a j)) atTop
      (𝓝 (Matrix.gram ℝ (fun i => combine (template d x) (r i)))) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa only [lattice,Matrix.of_apply,Matrix.gram_apply,pow_zero,one_apply_eq_self] using
    Projection.synchronized hν hS hp d 0 (r i) (r j) x a ha hl

theorem calibration {W : Submodule ℝ (H d x)} [FiniteDimensional ℝ W]
    {b : OrthonormalBasis κ ℝ W} (t : Table (template d x) W b ε) :
    ∃ c > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ a : ℕ → Spacing, Vanishing a →
      Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 y.val) →
      ∀ᶠ k in atTop, Accurate (lattice ν S p t.row (a k)) c ε := by
  let G := fun y => Matrix.gram ℝ (fun i => combine (template d y) (t.row i))
  have hg : Continuous G := by
    refine continuous_matrix fun i j => ?_
    simpa only [G,Matrix.gram_apply,pow_zero,one_apply_eq_self] using
      (Projection.synchronized hν hS hp d 0 (t.row i) (t.row j)).continuous hν hS hp
  have hd : 0 < |(G x).det| := abs_pos.mpr t.determinant
  have he : Accurate (G x) (|(G x).det| / 2) ε := ⟨half_lt_self hd,t.cross t⟩
  refine ⟨_,half_pos hd,?_⟩
  filter_upwards [(hg.tendsto x).eventually (accurate_near he)] with y hy
  intro a ha hl
  exact (lattice_limit hν hS hp d y t.row ha hl).eventually (accurate_near hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured
end
