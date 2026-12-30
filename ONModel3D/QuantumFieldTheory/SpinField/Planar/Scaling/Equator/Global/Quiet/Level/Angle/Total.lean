module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Sorted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Mixed

/-! The projections of compact ordered Euclidean words detect every
time-zero vector. Test first on slabs at distinct times and pass to
the corresponding sharp readings with the uniform square bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian Set
open Rigid.Special.Axis Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Margin.PlaneWord (placed_square_bound placed_inMeasure)
open Rigid.Special.Axis.MagneticNet (independentSlab trace_total)
open Recovery.Plane (space project)
open Selection.Letter.Packet.Field.Annulus renaming move → sampleMove
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (Total)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (T : Traces hm)

include ha hl hn T

theorem sample_separates (u : space Q) (h : ∀ (m : ℕ) (l : Fin m → Fin 2) (v : OrderedTest m),
    ⟪u,project Q (sampleWord (FirstZero.cluster_regular hν hS hp hQ) l v)⟫_ℂ = 0) : u = 0 := by
  refine trace_total hν hS ha hl hp hQ T u ?_ hn
  intro m b s hs hi
  let f (n : ℕ) (i : Fin m) (w : Field 2) := w
    (componentTest (b i).color (independentSlab n (b i).level (s i) (b i).point.2))
  let g (i : Fin m) (w : Field 2) :=
    T.read (b i).color (b i).level (b i).point.2 (sampleMove (Pi.single 0 (s i)) w)
  obtain ⟨R,hR⟩ := placed_square_bound hν hS ha hl hp hQ hm (fun i => (b i).color) s
    (fun i => (b i).plane_smooth) (fun i => (b i).plane_compact) (fun i => (b i).plane_nonneg)
  refine weak_product (f := f) (g := g) (Lp.memLp u.val)
    (fun _ _ => (continuous_eval_const _).aestronglyMeasurable) ?_ hR (sorted_zero b s (h m) hs hi)
  intro i
  exact placed_inMeasure hν hS ha hl hm (b i).color (s i)
    (T.limit (b i).color (b i).level (b i).point.2) (T.real (b i).color (b i).level (b i).point.2)

theorem sample_total :
    Total fun v : Σ m, (Fin m → Fin 2) × OrderedTest m =>
      project Q (sampleWord (FirstZero.cluster_regular hν hS hp hQ) v.2.1 v.2.2) := by
  let q := fun v : Σ m, (Fin m → Fin 2) × OrderedTest m =>
    project Q (sampleWord (FirstZero.cluster_regular hν hS hp hQ) v.2.1 v.2.2)
  let L := Submodule.span ℂ (range q)
  let D := L.topologicalClosure
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  change D = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun u hu => ?_
  rw [Submodule.mem_bot]
  refine sample_separates hν hS ha hl hn hp hQ T u fun m l v => ?_
  exact (D.mem_orthogonal' u).mp hu (q ⟨m,l,v⟩)
    (L.le_topologicalClosure (Submodule.subset_span ⟨_,rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
