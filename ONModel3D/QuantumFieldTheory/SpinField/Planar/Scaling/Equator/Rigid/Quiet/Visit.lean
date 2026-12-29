module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Residual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Countable

/-! A single cluster can be tested using arbitrarily late readings
near that law. The heat need not have a limit as a function of the law.
The visiting filter, rather than the ambient law space, has a countable basis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Critical.Interaction Collision Filter NonGaussian Trace
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {t : Trace.Trial}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
include hν hS hp

theorem visit
    (h : ∀ U ∈ 𝓝 Q, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ j in atTop, sample ν S p j ∈ U ∧ (t.band j).heat < ε) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (sample ν S p ∘ k) atTop (𝓝 Q) ∧
      Tendsto (fun i => (t.band (k i)).heat) atTop (𝓝 0) := by
  let L := atTop ⊓ comap (sample ν S p) (𝓝 Q)
  let B (j : ℕ) := (t.band j).heat
  have : L.IsCountablyGenerated :=
    Selection.probe_visit_countablyGenerated hν hS hp vanishing Q
  have : (L ⊓ comap B (𝓝 0)).NeBot := by
    refine inf_neBot_iff.mpr ?_
    intro A hA C hC
    obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_inf_iff_superset.mp hA
    obtain ⟨U,hU,hsub⟩ := mem_comap.mp hJ
    obtain ⟨V,hV,hVC⟩ := mem_comap.mp hC
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨j,⟨hx,hy⟩,hj⟩ := ((h U hU ε hε).and_eventually hI).exists
    refine ⟨j,hIJ ⟨hj,hsub hx⟩,hVC (hball ?_)⟩
    change dist (t.band j).heat 0 < ε
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (t.band j).heat_nonneg]
  obtain ⟨k,hk⟩ := (L ⊓ comap B (𝓝 0)).exists_seq_tendsto
  obtain ⟨hl,hb⟩ := tendsto_inf.mp hk
  obtain ⟨hk',hq⟩ := tendsto_inf.mp hl
  have hb' : Tendsto (B ∘ k) atTop (𝓝 0) := tendsto_comap_iff.mp hb
  exact ⟨k,hk',tendsto_comap_iff.mp hq,hb'⟩

theorem primary (hw : t.Tests ν S p mesh)
    (h : ∀ U ∈ 𝓝 Q, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ j in atTop, sample ν S p j ∈ U ∧ (t.band j).heat < ε) :
    Scales Q (Law.dimension p Q) ∧ Conformal (Magnetic.kernel Q) (Law.dimension p Q) := by
  obtain ⟨k,hk,hl,hh⟩ := visit hν hS hp h
  exact (primary_on_mesh hν hS hp (a := mesh ∘ k) (vanishing.comp hk) hl
    (hw.vanishes hν hS hp vanishing hk hh)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
