module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.WardTrace

/-! Modified from OSReconstruction, Chapter VI TestedWard
(ModularPhysics contributors, Apache-2.0). Apply real-trace uniqueness
to the Euclidean identity for the supplied time edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv

variable {N : ℕ+} {k : ℕ} {M : MomentFamily N} {A : OSIITimeContinuationStage 2 k}

variable {l : Fin (k+1) → Fin N}

set_option maxHeartbeats 600000 in
/-- Every positive real point annihilates the Ward defect of this word. -/
theorem edge_defect_positive
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (hos : IsOSMultiplet M) (he : TimeEdge (M (k+1) l) A)
    (a : Fin 2) (chi : SchwartzMap (Section43SpatialSpace 2 k) ℂ)
    (t : Fin k → ℝ) (ht : t ∈ section43TimeStrictPositiveRegion k) :
    timeWardDefect A a chi (osiiPositiveRealTimeEmbed t) = 0 := by
  let U := section43TimeStrictPositiveRegion k
  have hU : IsOpen U := isOpen_section43TimeStrictPositiveRegion k
  have hmem : Set.MapsTo osiiPositiveRealTimeEmbed U A.carrier :=
    fun t ht => timeStage_positive G t ht
  have hcont : ContinuousOn
      (fun t => timeWardDefect A a chi (osiiPositiveRealTimeEmbed t)) U :=
    (differentiableOn_timeWardDefect A a chi).continuousOn.comp
      continuous_osiiPositiveRealTimeEmbed.continuousOn hmem
  have hzero : Set.EqOn
      (fun t => timeWardDefect A a chi (osiiPositiveRealTimeEmbed t))
      (fun _ => (0 : ℂ)) U := by
    apply SCV.eqOn_open_of_compactSupport_schwartz_integral_eq_of_continuousOn
      hU hcont continuousOn_const
    intro phi hphi hsupport
    have hsource : SCV.SupportsInOpen (phi : (Fin k → ℝ) → ℂ) U :=
      ⟨hphi, hsupport⟩
    let p (j : Fin k) (s : Fin k → ℝ) :=
      timePairingPartial A (spatialCoordinateMultiplier j a chi) j
        (osiiPositiveRealTimeEmbed s)
    let q (j : Fin k) (s : Fin k → ℝ) :=
      (s j : ℂ) * A.distribution (osiiPositiveRealTimeEmbed s)
        (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} chi)
    have hp (j : Fin k) : Integrable (fun s => p j s * phi s) :=
      SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen hU
        ((differentiableOn_timePairingPartial A _ j).continuousOn.comp
          continuous_osiiPositiveRealTimeEmbed.continuousOn hmem) hsource
    have hq (j : Fin k) : Integrable (fun s => q j s * phi s) :=
      SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen hU
        ((Complex.continuous_ofReal.comp (continuous_apply j)).continuousOn.mul
          ((A.weaklyHolomorphic _).continuousOn.comp
            continuous_osiiPositiveRealTimeEmbed.continuousOn hmem)) hsource
    have hweak := edge_ward hos he a phi chi hsource
    have hpair (j : Fin k) :
        (∫ s, A.distribution (osiiPositiveRealTimeEmbed s)
          (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} chi) *
          timeCoordinateMultiplier j phi s) = ∫ s, q j s * phi s := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        simp only [timeCoordinateMultiplier_apply, q]
        ring
    have hibp (j : Fin k) := edge_integrate_parts G
      (spatialCoordinateMultiplier j a chi) j phi hsource
    simp_rw [hibp, hpair] at hweak
    have hsum : (∑ j : Fin k,
        ((∫ s, p j s * phi s) + (∫ s, q j s * phi s))) = 0 := by
      have heq : (∑ j : Fin k,
          (-(∫ s, p j s * phi s) - (∫ s, q j s * phi s))) =
          -(∑ j : Fin k, ((∫ s, p j s * phi s) + (∫ s, q j s * phi s))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      change (∑ j : Fin k,
        (-(∫ s, p j s * phi s) - (∫ s, q j s * phi s))) = 0 at hweak
      rw [heq, neg_eq_zero] at hweak
      exact hweak
    calc
      _ = ∫ s, ∑ j : Fin k, (p j s * phi s + q j s * phi s) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun s => by
          simp only [timeWardDefect, osiiPositiveRealTimeEmbed, p, q,
            Finset.sum_mul, add_mul]
      _ = ∑ j : Fin k, ∫ s, (p j s * phi s + q j s * phi s) :=
        integral_finsetSum _ (fun j _ => (hp j).add (hq j))
      _ = ∑ j : Fin k, ((∫ s, p j s * phi s) + (∫ s, q j s * phi s)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact integral_add (hp j) (hq j)
      _ = 0 := hsum
      _ = _ := by simp
  exact hzero ht

def TimeWard (A : OSIITimeContinuationStage 2 k) : Prop :=
  ∀ (a : Fin 2) (χ : SchwartzMap (Section43SpatialSpace 2 k) ℂ)
    (z : OSIITimeGapSpace k), z ∈ A.carrier → timeWardDefect A a χ z = 0

theorem timeWard_of_edge (G : OSIIFullTimeStageVladimirovGrowthData A)
    (hos : IsOSMultiplet M) (he : TimeEdge (M (k+1) l) A) : TimeWard A := by
  intro a χ z hz
  have hc : IsConnected A.carrier := by rw [G.fullCarrier]; exact isConnected_osiiTimeRightHalfPlane k
  exact SCV.identity_theorem_totally_real A.carrier_open hc
    (differentiableOn_timeWardDefect A a χ)
    (isOpen_section43TimeStrictPositiveRegion k)
    ⟨fun _ => 1,by intro i; norm_num⟩
    (timeStage_positive G) (edge_defect_positive G hos he a χ) z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
