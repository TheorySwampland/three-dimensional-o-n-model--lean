module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Existence

/-! The supporting law still has a quiet realization. It therefore
admits a fresh use of the physical angle estimate in its own units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Set MeasureTheory Filter Real Critical Collision NonGaussian Orbit
open Selection.Speed (spacing)
open Equator.Quiet (centres width centres_subset orbit_subset centres_nonempty)
open scoped Topology ENNReal

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2}
    {M : ℕ → ℝ → ℝ} {T w e : ℕ → ℝ} {D : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Equator.Quiet.Bounded M) (ht : Window.Transport M T w D)
include hν hS hp hb ht

theorem quiet (hP : P ∈ centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D)) :
    ∃ Q ∈ centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D),
      ∃ (s : ℕ → ℝ) (q : ℝ),
      Tendsto (fun i => timeAct p (s i) P) atTop (𝓝 Q) ∧
      1 < q ∧ q < 3 / 2 ∧ 0 < line Q 1 ∧
      (∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) ∧
      axialSpectrum Q ≤ (volume.restrict (Ioi 0)).withDensity
        (fun y : ℝ => ENNReal.ofReal (exp 1 * line Q 1 * y ^ (q-1))) := by
  have hK := centres_subset (probe_trajectory hν hS hp) hP
  obtain ⟨Q,hQ,s,q,hs,hl,hu,hpos,hb'⟩ := support hν hS hp hK
  refine ⟨Q,orbit_subset hν hS hp hb ht hP ?_,s,q,hs,hl,hu,hpos,hb',cap hν hS hp hQ hb'⟩
  exact mem_closure_of_tendsto hs (.of_forall fun i => ⟨s i,rfl⟩)

theorem first (hs : Tables M T (width D) e) :
    ∃ Q ∈ centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D),
      ∃ q : ℝ, 1 < q ∧ q < 3 / 2 ∧ 0 < line Q 1 ∧
      (∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) ∧
      axialSpectrum Q ≤ (volume.restrict (Ioi 0)).withDensity
        (fun y : ℝ => ENNReal.ofReal (exp 1 * line Q 1 * y ^ (q-1))) := by
  obtain ⟨P,hP⟩ := centres_nonempty (probe_trajectory hν hS hp) hb ht hs
  obtain ⟨Q,hQ,_,q,_,hh⟩ := quiet hν hS hp hb ht hP
  exact ⟨Q,hQ,q,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
