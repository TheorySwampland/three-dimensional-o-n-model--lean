module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Great

/-! A great-circle symmetry sends the physical wedge to the radius-two
disk while preserving the vacuum and the source. It transports the full
variational score, including its entropy integrability. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Filter MeasureTheory NonGaussian Set
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)

theorem score_move {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {ξ Ω : H} {U : Motion H}
    (hM : conjugate U M = N) (hξ : U ξ = ξ) (hΩ : U Ω = Ω) :
    score M (expect ξ) (expect Ω) = score N (expect ξ) (expect Ω) := by
  let e : ↥M ≃ ↥N := Equiv.subtypeEquiv U.conjStarAlgEquiv.toEquiv (fun X => by
    change X ∈ M ↔ U.conjStarAlgEquiv X ∈ N
    rw [← hM,mem_conjugate,StarAlgEquiv.symm_apply_apply])
  have he (X : M) : (e X).val = U.conjStarAlgEquiv X.val := rfl
  have hf {x : H} (hx : U x = x) (X : H →L[ℂ] H) :
      expect x (U.conjStarAlgEquiv X) = expect x X := by
    have hv : U.symm x = x := U.symm_apply_eq.mpr hx.symm
    rw [expect_apply,expect_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hv]
    simpa only [hx] using U.inner_map_map x (X x)
  funext t
  rw [score,score]
  refine e.iSup_congr fun X => ?_
  rw [he,← map_star,← map_mul,← map_mul,hf hξ,hf hξ,hf hΩ]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

/-- The exact relative entropy of the spherical source on a hemisphere. -/
theorem relative_disk (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ F _ => ∀ T,
      IntegrableOn (integrand (score (planeNet G.net (Metric.ball 0 2))
        (expect (ξ T)) (expect G.vacuum))) (Ioi 0) ∧
      relative (planeNet G.net (Metric.ball 0 2)) (expect (ξ T)) (expect G.vacuum) =
        T * deriv F T - F T) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY T
  obtain ⟨V,hΩ,hξ,hV⟩ := Disk.hemisphere hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have h := relative_wedge hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY T
  rw [relative,← score_move hV (hξ T) hΩ]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
