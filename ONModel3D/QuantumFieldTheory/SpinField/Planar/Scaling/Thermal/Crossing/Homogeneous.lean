module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Recovery
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! On non-Gaussian realizations the separated conformal data can
be tested before the radial projection and the lattice heat line.
They imply full scaling, hence the projection gives the spin bound.
The resulting recovery holds on every realizing sequence. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter NonGaussian
open Crossing (Spectrum)
open Equator.Rigid (line)

/-- The spin estimate is derived from the magnetic space.
The thermal comparison may be made on a further subsequence. -/
def ProjectionTest (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest) : Prop :=
  ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u →
    HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
    HasNonGaussianMarginal Q →
      ∃ (Δ : ℝ) (μ : Spectrum), Nonempty (Projected Q Δ μ) ∧
        (Scales Q Δ → ∃ (v : ℕ → ℕ) (L : Line Q), StrictMono v ∧
          L.Dominates μ ∧ L.Visible μ ∧
          Estimate ν hS f (u := u ∘ v) (fun i => hup (v i)) L)

namespace ProjectionTest

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}
    {Q : FieldLaw 2}

theorem visible (h : ProjectionTest ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist)
    (hQ : Q ∈ clusterLaws ν S f) (hp : 0 < line Q 1) :
    ∃ Δ : ℝ, Δ < 1 ∧ Crossing.Homogeneous Q Δ := by
  obtain ⟨w,hw,hg,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  obtain ⟨k,hk,hu⟩ := strictMono_subseq_of_tendsto_atTop hg
  have ha := vanishing_reciprocal hu (fun i => hw (k i))
  have hc := Selection.probe_limit_of_tendsto hν hS hf ha (hl.comp hk.tendsto_atTop)
  obtain ⟨Δ,_,⟨d⟩,_⟩ := h _ _ _ hu hc (Crossing.strict_of_axis hν hS hf ht hQ hp).1
  exact ⟨Δ,by linarith only [d.upper],d.homogeneous⟩

theorem recovers (h : ProjectionTest ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) : Recovers ν hS f := by
  refine recover_of_marginal hν hf ht fun u hup Q hu hc hng => ?_
  have hQ : Q ∈ clusterLaws ν S f := ⟨_,vanishing_reciprocal hu hup,hc.1⟩
  obtain ⟨Δ,μ,⟨d⟩,hl⟩ := h u hup Q hu hc hng
  have hs := Crossing.scales_of_homogeneous hν hS hf
    (fun _ => h.visible hν hf ht) hQ d.homogeneous (by linarith only [d.upper])
  obtain ⟨v,L,hv,h₁,h₂,he⟩ := hl hs
  exact ⟨v,L,Δ,μ,hv,⟨d.toRadial hν hS hf hQ hs⟩,h₁,h₂,he⟩

end ProjectionTest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
