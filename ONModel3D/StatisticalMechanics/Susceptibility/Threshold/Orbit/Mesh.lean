module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Lattice
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection
import Mathlib.Order.Filter.AtTopBot.Finite

/-! Integer mesh extraction along a moving dyadic level. The strict
subsequence also carries convergence of the joint field moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical NonGaussian Planar.Scaling
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Projection (mesh rebase)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {N J u i k : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)

def mesh_law (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (f : RealTest) (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (i k : ℕ) : FieldLaw 2 :=
  law ν S (probeUnit ν S f) (reciprocal (4 * 2^k * N i)
    (Nat.mul_pos (by positivity) (hN i)))

include hν hS hf

theorem initial :
    ∃ Q ∈ primaryLaws ν S f, ∃ u, Realizes ν S f u Q := by
  obtain ⟨_,_,h⟩ := Uniqueness.exists_realization hν hS hf
  obtain ⟨Q,hQ,_⟩ := extract_primary hν hS hf h.cluster
    (.inl (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact ⟨Q,hQ,(Uniqueness.realizes_iff hν hS hf).mp hQ.1⟩

theorem realize_subseq (hp : ∀ i, 0 < u i) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hp i)))
      atTop (𝓝 Q)) : ∃ v : ℕ → ℕ, StrictMono v ∧ Realizes ν S f (u ∘ v) Q := by
  obtain ⟨v,hv,h⟩ := strictMono_subseq_of_tendsto_atTop hu
  have hp' (i : ℕ) : 0 < (u ∘ v) i := hp (v i)
  exact ⟨v,hv,h,hp',Selection.probe_limit_of_tendsto hν hS hf
    (vanishing_reciprocal h hp') (hl.comp hv.tendsto_atTop)⟩

theorem mesh_extract (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop)
    (ha : Approaches (mesh_law ν S f N hN) J (primaryLaws ν S f))
    (hi : Tendsto i atTop atTop) (hk : Tendsto k atTop atTop)
    (hj : ∀ᶠ r in atTop, k r ≤ J (i r)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ Q ∈ primaryLaws ν S f,
      Realizes ν S f (mesh (N ∘ (i ∘ v)) (k ∘ v)) Q := by
  obtain ⟨Q,hQ,w,hw,hl⟩ := ha i k hi hk hj
  have hu := Projection.mesh_late (hLate.comp (hi.comp hw.tendsto_atTop)) (k ∘ w)
  obtain ⟨v,hv,h⟩ := realize_subseq (Q := Q) hν hS hf
    (u := mesh (N ∘ (i ∘ w)) (k ∘ w))
    (fun r => Nat.mul_pos (by positivity) (hN (i (w r)))) hu hl
  exact ⟨w ∘ v,hw.comp hv,Q,hQ,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
end
