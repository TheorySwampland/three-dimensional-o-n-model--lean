module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Reading

/-! Identifying the physical Gram entries from integer meshes.
The two preparations and the time can have their own realizing
subsequence. Even a cluster value of each lattice reading suffices.
The equality then holds for every radial realization of the law. -/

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

open Projection (readingAt grid)

def singleton (t : Spin.Test) : Projection.Row := Finsupp.single t 1

theorem combine_singleton (t : Spin.Test) :
    Projection.combine (template d x) (singleton t) = template d x t := by
  simp [Projection.combine,singleton]

include hν hS hp in
theorem readings (n : ℕ) (i j : Spin.Test) :
    Synchronized ν S p
      (fun a => readingAt (grid ν S p a) n (singleton i) (singleton j))
      (fun y => ⟪(step d y ^ n) (template d y i),template d y j⟫_ℝ) := by
  simpa only [combine_singleton] using Projection.synchronized hν hS hp d n
    (singleton i) (singleton j)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Agrees (T : V →L[ℝ] V) (v : Spin.Test → V) : Prop :=
  ∀ (n : Fin 3) (i j : Spin.Test), ∃ u, ∃ h : Realizes ν S p u x.val,
    MapClusterPt ⟪(T ^ n.val) (v i),v j⟫_ℝ atTop (fun k =>
      readingAt (grid ν S p (reciprocal (u k) (h.pos k))) n.val (singleton i) (singleton j))

include hν hS hp in
theorem agrees_iff (T : V →L[ℝ] V) (v : Spin.Test → V) :
    Agrees x T v ↔ ∀ n : ℕ, n ≤ 2 → ∀ i j,
      ⟪(T ^ n) (v i),v j⟫_ℝ = ⟪(step d x ^ n) (template d x i),template d x j⟫_ℝ := by
  have hlim {u : ℕ → ℕ} (h : Realizes ν S p u x.val) (n : ℕ) (i j : Spin.Test) :=
    readings hν hS hp d n i j x _ (vanishing_reciprocal h.strict h.pos) h.limit.1
  constructor
  · intro h n hn i j
    obtain ⟨u,hu,hh⟩ := h ⟨n,Nat.lt_succ_of_le hn⟩ i j
    obtain ⟨s,hs,ht⟩ := hh.tendsto_subseq
    exact tendsto_nhds_unique ht ((hlim hu n i j).comp hs.tendsto_atTop)
  intro h n i j
  obtain ⟨u,hu⟩ := (realizes_iff hν hS hp).mp x.property
  refine ⟨u,hu,?_⟩
  rw [h n.val (Nat.le_of_lt_succ n.isLt)]
  exact (hlim hu n.val i j).mapClusterPt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured
end
