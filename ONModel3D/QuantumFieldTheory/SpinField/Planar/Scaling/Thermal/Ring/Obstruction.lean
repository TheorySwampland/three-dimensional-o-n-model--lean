module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

/-! Fixed geometry tests for low charges on the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory NonGaussian
open Thermal.Ring (radius)
open Delete (observe Cover)
open Delete.Bond (Sample)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : ℕ → ℕ}
    {d : ℝ} {B K : ℕ} {T : ℕ → ℝ} {ι : Type*} {l : Filter ι}
    {v : Belt Sample B K} {N : ι → ℕ} {P : ι → Wall.Pair}

/-- The two detector families may be chosen independently, and both
must refer to the same pair of original sources. -/
structure Readings (l : Filter ι) (v : Belt Sample B K) (T : ℕ → ℝ)
    (N : ι → ℕ) (P : ι → Wall.Pair) (m d : ℝ) : Prop where
  positive : 0 < m
  geometry : ∀ᶠ i in l, Wall.Geometry (P i) B K (N i)
  source : Tendsto (fun i => ∫ σ, (P i).source σ ∂Wall.vacuum) l (𝓝 1)
  detect : ∀ e, Nonempty (Wall.Detection l v N (fun i => observe (P i) B K (N i)) m e)
  cover : ∃ C : ℝ, ∀ c > C, ∀ᶠ i in l, Cover (P i) B K (N i) d c
  moment : Nonempty (Wall.Lattice l B K T N fun i => observe (P i) B K (N i))

theorem Readings.excludes [l.NeBot] {m : ℝ} (h : Readings l v (Unit.T ν) N P m d)
    (ht : Current.BoundedTwist) (hν : IsFreeBoundaryState betaChi ν)
    (hT : Tendsto (Unit.T ν) atTop atTop) (hp : Positive betaChi (Unit.T ν) Thermal.m)
    (hn : Tendsto N l atTop) (hs : v.spin = Prod.fst)
    (hv : ∀ n, v.law n = Delete.law K (radius B K n)) : False := by
  have ha : Preparation l v N (fun i => observe (P i) B K (N i)) m :=
    ⟨hn, hs, hv, h.geometry,
      h.geometry.mono fun i hi => Delete.frame_local hs hi _ m, h.source, h.detect⟩
  obtain ⟨U, hu⟩ := h.cover
  have hd := fun n b => congrFun (hv n) b
  obtain ⟨A, hA, hsing⟩ := Delete.Cover.single_eventual ht U
  have hsingle := hsing v hs hd l N P m d hn h.geometry hu
  obtain ⟨C, hC, hdbl⟩ := Delete.Cover.eventual ht U
  have hwall := hdbl l N P B K d h.geometry hu
  obtain ⟨z, _, hz⟩ := uniform_cut ht h.positive hA hC
  obtain ⟨hsr⟩ := h.moment
  apply ha.excludes (z := z) (d := d) hν hT hp
    (hsr.toSeries (h.geometry.mono fun _ hgeom => hgeom.fits))
  apply Eventually.of_forall
  intro q
  filter_upwards [h.geometry, hwall, hsingle] with i hg he hc b _ hb
  have hb' : b ∈ Set.Icc 0 betaChi :=
    ⟨(half_pos Threshold.betaChi_pos).le.trans hb.1, hb.2⟩
  exact ⟨0, (z.threshold_pos v.collar v.size d).le, _,
    hz v hs (congrFun (hv (N i))) hg hc he
      (fun _ ht => Fourth.bound hg ht.1) b hb'⟩

/-- A low-charge trial along a further realization of the selected
lengths. The auxiliary index can include all the preparation scales.
The belt is only a way of packaging the given spin and bond law. -/
def WallTest (T : ℕ → ℝ) (u : ℕ → ℕ) (d : ℝ) : Prop :=
  ∃ B K : ℕ, 8 < B ∧ 256 ≤ K ∧ ∀ v : Belt Sample B K,
    v.spin = Prod.fst → (∀ n, v.law n = Delete.law K (radius B K n)) →
    ∃ (α : Type) (w : Filter α) (j : α → ℕ) (P : α → Wall.Pair) (a : ℝ),
      w.NeBot ∧ Tendsto j w atTop ∧ Readings w v T (u ∘ j) P a d

theorem WallTest.impossible (h : WallTest (Unit.T ν) u d)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Tendsto (Unit.T ν) atTop atTop)
    (ht : Current.BoundedTwist) (hp : Positive betaChi (Unit.T ν) Thermal.m)
    {η c C : ℝ} (hg : Reheat.Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hu : Tendsto u atTop atTop) : False := by
  obtain ⟨B, K, hB, hK, hprep⟩ := h
  obtain ⟨v, hs, hv⟩ := hg.exists_belt hη hc ht hB hK
  obtain ⟨α, w, j, P, a, hw, hj, hr⟩ := hprep v hs hv
  exact hr.excludes ht hν hT hp (hu.comp hj) hs hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
