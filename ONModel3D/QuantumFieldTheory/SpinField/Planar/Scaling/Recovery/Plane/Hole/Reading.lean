module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding

/-! The whole-plane embedding takes the bounded cylinder reading on
each row to its actual finite sample square-root vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reading

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset Filter
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (data sample)
open NonGaussian (betaChi)
open scoped Topology

variable (r : Reading)

def waveVector (p : Light.Index) : Light.Wave.Layer p :=
  Project.read (data (sample p.2.1)) (Light.Patch.total p) (r.wave p)

theorem waveVector_eq (p : Light.Index) :
    r.waveVector p = ∑ x : UniqueCFT.Entropy.Pattern r.s, (r.f x : ℂ) • Light.Plane.sampleAtom p x := by
  ext z
  change (r.waveVector p).ofLp z =
    (∑ x : UniqueCFT.Entropy.Pattern r.s, (r.f x : ℂ) • Light.Plane.sampleAtom p x).ofLp z
  by_cases h : r.s ⊆ Light.Patch.total p
  · have hcoord (x : UniqueCFT.Entropy.Pattern r.s) :
        (((r.f x : ℂ) • Light.Plane.sampleAtom p x).ofLp z) =
          (r.f x : ℂ) * (if Light.Wave.restrictBits h z = x then Light.Wave.state.val p z else 0) := by
      rw [Light.Plane.sampleAtom, dite_eq_left h]
      rfl
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [hcoord, waveVector, Project.read_apply, wave, dite_eq_left h]
    rw [sum_eq_single (Light.Wave.restrictBits h z)]
    · simp only [ite_true]
      change ((r.f (Light.Wave.restrictBits h z) *
        Real.sqrt (UniqueCFT.Entropy.weight (data (sample p.2.1)) z) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul]
      rfl
    · intro x _ hx
      simp [hx.symm]
    · simp
  · simp [waveVector, Project.read_apply, wave, h, Light.Plane.sampleAtom]

def latticeSeq (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ → Reading) :
    Light.Ultra.sections (Light.Plane.family ν) :=
  ⟨fun i => (r i).lattice ν, 1, fun i => (r i).norm_lattice_le_one ν⟩

def waveSeq (r : ℕ → Reading) : Light.Ultra.sections Light.Wave.Layer :=
  ⟨fun p => (r p.1).waveVector p, 1, fun p =>
    Project.norm_read_le_one _ _ ((r p.1).abs_wave_le_one p)⟩

set_option maxHeartbeats 800000 in
theorem embed_latticeSeq {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (r : ℕ → Reading) :
    Light.Plane.embed hν hv (Light.Ultra.vector U (latticeSeq ν r)) =
      Light.Ultra.vector V (waveSeq r) := by
  rw [Light.Plane.embed_vector]
  apply Light.Plane.vector_of_row_error hv
  intro i
  have hi : ∀ᶠ p in Light.mesh (pure i), p.1 = i := by
    rw [Light.eventually_mesh, eventually_pure]
    simp
  have hlim : Tendsto (fun p : Light.Index =>
      ∑ x : UniqueCFT.Entropy.Pattern (r i).s, |(r i).f x| *
        ‖Light.Plane.restrict ν p (Light.Plane.atom ν x) - Light.Plane.sampleAtom p x‖)
      (Light.mesh (pure i)) (𝓝 0) := by
    have h := tendsto_finsetSum univ fun x (_ : x ∈ univ) =>
      (Light.Plane.atom_limit hν (pure i) (x : UniqueCFT.Entropy.Pattern (r i).s)).const_mul |(r i).f x|
    simpa only [mul_zero, sum_const_zero] using h
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hi.mono fun p hp => ?_) hlim
  change ‖Light.Plane.restrict ν p ((r p.1).lattice ν) - (r p.1).waveVector p‖ ≤ _
  rw [hp, lattice, map_sum, waveVector_eq, ← sum_sub_distrib]
  simp only [map_smul, ← smul_sub]
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reading
end
