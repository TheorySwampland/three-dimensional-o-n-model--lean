module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Laplace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed

/-! The lower heat reading along visits to a magnetic law. A spectrum
for this reading on one orbit suffices. The readings on other orbits
and the upper limits at the same laws are unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Critical.Interaction Collision Filter NonGaussian Trace Orbit
open scoped Topology ENNReal

def lower (t : Trace.Trial) (ν : State) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) : ℝ≥0∞ :=
  liminf (fun j => ENNReal.ofReal (t.band j).heat)
    (atTop ⊓ comap (sample ν S p) (𝓝 Q))

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {t : Trace.Trial}

theorem lower_le {ε : ℝ} (h : ∀ U ∈ 𝓝 Q,
    ∃ᶠ j in atTop, sample ν S p j ∈ U ∧ (t.band j).heat < ε) :
    lower t ν S p Q ≤ ENNReal.ofReal ε := by
  apply liminf_le_of_frequently_le'
  intro hn
  obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_inf_iff_superset.mp hn
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp hJ
  obtain ⟨j,⟨hx,hy⟩,hj⟩ := ((h U hU).and_eventually hI).exists
  exact hIJ ⟨hj,hsub hx⟩ (ENNReal.ofReal_le_ofReal hy.le)

theorem visit_of_lower_lt {ε : ℝ} (hε : 0 < ε) (h : lower t ν S p Q < ENNReal.ofReal ε)
    (U : Set (FieldLaw 2)) (hU : U ∈ 𝓝 Q) :
    ∃ᶠ j in atTop, sample ν S p j ∈ U ∧ (t.band j).heat < ε := by
  have he : ∀ᶠ j in atTop ⊓ comap (sample ν S p) (𝓝 Q), sample ν S p j ∈ U :=
    mem_of_superset (mem_inf_of_right (mem_comap.mpr ⟨_,hU,Set.Subset.rfl⟩)) Set.Subset.rfl
  unfold lower at h
  have hf := frequently_lt_of_liminf_lt (by isBoundedDefault) h
  exact ((hf.and_eventually he).filter_mono inf_le_left).mono fun _ h =>
    ⟨h.2,(ENNReal.ofReal_lt_ofReal_iff hε).mp h.1⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : t.Sparse) (hQ : Q ∈ clusterLaws ν S p)
    (ha : Law.Trace.AxisSpectrum (fun u => (lower t ν S p (timeAct p u Q)).toReal))

include hν hS hp hs hQ ha

/-- An infinite lower limit also has real part zero. After propagation
we use a second visit at level one to obtain a genuine finite zero. -/
theorem zero_translate : ∃ u, lower t ν S p (timeAct p u Q) = 0 := by
  obtain ⟨r,hr⟩ := zero_of_windows ha (by
    intro ε hε
    obtain ⟨B,hB⟩ := shift hν hS hp hs hQ hε
    refine ⟨B,fun u => ?_⟩
    obtain ⟨s,hs',hl⟩ := hB u
    refine ⟨s,hs',?_⟩
    simpa only [ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (lower_le hl))
  obtain ⟨B,hB⟩ := shift hν hS hp hs hQ one_pos
  obtain ⟨s,hs',hl⟩ := hB (r+B)
  have hf := (lower_le hl).trans_lt ENNReal.ofReal_lt_top
  have hz := propagate ha (show r ≤ s by linarith only [(abs_le.mp hs').1])
  rw [hr,mul_zero] at hz
  exact ⟨s,(ENNReal.ofReal_toReal hf.ne).symm.trans
    (by rw [le_antisymm hz ENNReal.toReal_nonneg, ENNReal.ofReal_zero])⟩

theorem primary_of_spectrum (hw : t.Tests ν S p mesh) :
    Scales Q (Law.dimension p Q) ∧ Conformal (Magnetic.kernel Q) (Law.dimension p Q) := by
  obtain ⟨u,hu⟩ := zero_translate hν hS hp hs hQ ha
  have h := primary hν hS hp (Q := timeAct p u Q) hw (by
    intro U hU ε hε
    exact visit_of_lower_lt hε (hu.trans_lt (ENNReal.ofReal_pos.mpr hε)) U hU)
  have he := (fixed_iff_scales hν hS hp (timeAct_mem hν hS hp hQ u)).mpr ⟨_,h.1⟩ (-u)
  rw [← timeAct_add hν hS hp hQ, neg_add_cancel, timeAct_zero hν hS hp hQ] at he
  rwa [← he] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
end
