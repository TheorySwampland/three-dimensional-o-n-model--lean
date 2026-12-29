module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex

/-! Compact tests with strictly positive time detect the whole complex time-zero space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open FirstZero (RegularLaw)
open Recovery.Plane (space future futureSpace)
open Recovery.Strong.Magnetic (Window info)
open Stress.Shear.Net
open scoped Topology

variable {Q : FieldLaw 2} {U : Set (Point 2)} {u : Lp ℂ 2 Q.toMeasure}

theorem complex_record_eq_zero (hm : RegularLaw Q)
    (hinfo : AEStronglyMeasurable[info U] (⇑u) Q.toMeasure)
    (hz : ∀ (g : Window U) (n : ℕ),
      (∫ ω, star (u ω) * (((ω g.val)^n : ℝ) : ℂ) ∂Q.toMeasure) = 0) :
    u = 0 := by
  have hu : MemLp (fun ω => star (u ω)) 2 Q.toMeasure := (Lp.memLp u).star
  have hread (L : ℂ →L[ℝ] ℝ) :
      (fun ω => L (star (u ω))) =ᵐ[Q.toMeasure] (0 : Field 2 → ℝ) := by
    refine real_record_eq_zero hm (L.comp_memLp' hu)
      (L.continuous.measurable.comp (continuous_star.measurable.comp (Lp.stronglyMeasurable u).measurable))
      (L.continuous.comp_aestronglyMeasurable (continuous_star.comp_aestronglyMeasurable hinfo)) ?_
    intro g n
    have hg := Complex.ofRealCLM.comp_memLp' (Law.memLp_power hm.products g.val n)
    have hi := hu.integrable_mul hg
    have hL := L.integral_comp_comm hi
    change (∫ ω, L (star (u ω) * (((ω g.val)^n : ℝ) : ℂ)) ∂Q.toMeasure) =
      L (∫ ω, star (u ω) * (((ω g.val)^n : ℝ) : ℂ) ∂Q.toMeasure) at hL
    rw [hz g n,map_zero] at hL
    refine (integral_congr_ae (.of_forall fun ω => ?_)).trans hL
    rw [mul_comm (star (u ω)), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  apply Lp.ext
  filter_upwards [hread Complex.reCLM, hread Complex.imCLM, Lp.coeFn_zero ℂ 2 Q.toMeasure] with ω hr hi h0
  have he : star (u ω) = 0 := Complex.ext hr hi
  exact (star_eq_zero.mp he).trans h0.symm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem future_power_eq_zero (hm : RegularLaw Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (x : space Q)
    (hz : ∀ (g : Window future) (n : ℕ),
      (∫ ω, star (x.val ω) * (((ω g.val)^n : ℝ) : ℂ) ∂Q.toMeasure) = 0) :
    x = 0 := by
  have hmem := Recovery.Plane.supported hν hS ha hl hn x.property
  have he := complex_record_eq_zero hm (mem_lpMeas_iff_aestronglyMeasurable.mp hmem) hz
  exact Subtype.ext he

theorem future_eq_zero (hm : RegularLaw Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (x : space Q)
    (hz : ∀ (n : ℕ) (f : Fin n → SpinTest 2),
      (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ future) →
      (∫ ω, star (x.val ω) * ((∏ i, ω (f i) : ℝ) : ℂ) ∂Q.toMeasure) = 0) :
    x = 0 := by
  refine future_power_eq_zero hm hν hS ha hl hn x fun g n => ?_
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    hz n (fun _ => g.val) (fun _ => g.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
