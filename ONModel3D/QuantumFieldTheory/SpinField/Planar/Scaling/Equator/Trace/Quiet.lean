module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Energy

/-! On a quiet orbit a sparse low reading suffices. A cluster of
low readings is fixed by the magnetic test, so all fixed translates
of the same readings go to zero. The spectral argument then gives
an exact zero on the original orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial

open Critical Collision NonGaussian Orbit Filter TopologicalSpace
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {A : FieldLaw 2 → ℝ}
    {t : Trial} {Q : FieldLaw 2}

namespace Tracks

variable (h : t.Tracks ν S p A) (hw : t.Tests ν S p mesh) (hs : t.Sparse)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include h hw hs hν hS hp

theorem translates (hQ : Q ∈ clusterLaws ν S p) :
    ∃ s : ℕ → ℝ, ∀ u, Tendsto (fun j => A (timeAct p (s j + u) Q)) atTop (𝓝 0) := by
  let K := clusterLaws ν S p
  have : MetrizableSpace ↥K := clusterLaws_metrizable hν hS hp
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp (clusterLaws_compact hν hS hp)
  choose r hr using fun j : ℕ =>
    h.small hs hν hS hp hQ (show (0 : ℝ) < 1 / (j + 1 : ℝ) by positivity)
  let Y (j : ℕ) : K := ⟨timeAct p (r j) Q, timeAct_mem hν hS hp hQ _⟩
  have hy : Tendsto (fun j => A (Y j).val) atTop (𝓝 0) :=
    squeeze_zero (fun j => h.nonneg hν hS hp (Y j).property) hr
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨P, _, k, hk, hl⟩ := (isCompact_univ : IsCompact (Set.univ : Set ↥K)).tendsto_subseq
    (x := Y) (fun _ => Set.mem_univ _)
  have hc := continuousOn_iff_continuous_domRestrict.mp (h.continuous hν hS hp)
  have hz : A P.val = 0 :=
    tendsto_nhds_unique ((hc.tendsto P).comp hl) (hy.comp hk.tendsto_atTop)
  refine ⟨r ∘ k, fun u => ?_⟩
  have hm : Set.MapsTo (timeAct p u) K K := fun _ hR => timeAct_mem hν hS hp hR u
  have ht := (continuousOn_timeAct hν hS hp u).mapsToRestrict hm
  have ha := ((hc.comp ht).tendsto P).comp hl
  change Tendsto (fun j => A (timeAct p u (timeAct p (r (k j)) Q))) atTop
    (𝓝 (A (timeAct p u P.val))) at ha
  rw [h.fixed hw hν hS hp P.property hz u, hz] at ha
  exact ha.congr fun j => by rw [add_comm, Function.comp_apply, timeAct_add hν hS hp hQ]

theorem zero (hQ : Q ∈ clusterLaws ν S p)
    (ha : Law.Trace.AxisSpectrum (fun u => A (timeAct p u Q))) :
    A Q = 0 := by
  obtain ⟨B, hB⟩ := (clusterLaws_compact hν hS hp).bddAbove_image (h.continuous hν hS hp)
  have hv := ha.profile (B := B) fun u => hB ⟨_, timeAct_mem hν hS hp hQ u, rfl⟩
  obtain ⟨s, hsmall⟩ := h.translates hw hs hν hS hp hQ
  obtain ⟨u, hu⟩ := hv.exists_zero hsmall
  have he := h.fixed hw hν hS hp (timeAct_mem hν hS hp hQ u) hu (-u)
  rw [← timeAct_add hν hS hp hQ, neg_add_cancel, timeAct_zero hν hS hp hQ] at he
  exact (congrArg A he).trans hu

theorem equality {m δ : FieldLaw 2 → ℝ}
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (ha : ∀ P ∈ Equator.equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Law.Trace.AxisSpectrum (fun u => A (timeAct p u P)))) :
    Equator.equality (clusterLaws ν S p) (timeAct p) δ =
      Equator.fixed (clusterLaws ν S p) (timeAct p) := by
  refine Set.Subset.antisymm ?_ hi.fixed_subset_equality
  intro P hP
  obtain ⟨a⟩ := ha P hP
  exact ⟨hP.1, h.fixed hw hν hS hp hP.1 (h.zero hw hs hν hS hp hP.1 a)⟩

end Tracks
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial
