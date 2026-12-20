module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.LaplaceUnique
public import ONModel3D.StatisticalMechanics.Recovery
import Mathlib.MeasureTheory.Constructions.Projective

/-! Joint laws of all nearest-neighbour inner products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

abbrev BondRange := ↥(Set.Icc (-1:ℝ) 1)
abbrev BondConfiguration := LatticeBond → BondRange

def bondField (N : ℕ+) : C(SpinConfiguration N,BondConfiguration) :=
  ⟨fun σ e => ⟨bondValue N e σ,abs_le.mp (abs_bondValue_le e σ)⟩,
    continuous_pi fun e => (bondValue N e).continuous.subtype_mk _⟩

def bondLaw (μ : ProbabilityMeasure (SpinConfiguration N)) : Measure BondConfiguration :=
  μ.toMeasure.map (bondField N)

instance (μ : ProbabilityMeasure (SpinConfiguration N)) : IsProbabilityMeasure (bondLaw μ) :=
  ⟨by rw [bondLaw,Measure.map_apply (bondField N).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

def bondBlock (N : ℕ+) (S : Finset LatticeBond) :
    C(SpinConfiguration N,↥S → BondRange) :=
  ⟨fun σ i => bondField N σ i.val,continuous_pi fun i =>
    (continuous_apply i.val).comp (bondField N).continuous⟩

def negCoordinate (S : Finset LatticeBond) (i : ↥S) : C(↥S → BondRange,ℝ) :=
  ⟨fun z => -(z i).val,(continuous_subtypeVal.comp (continuous_apply i)).neg⟩

theorem laplace_bondBlock (S : Finset LatticeBond) (d : LatticeBond → ℝ) :
    (Laplace.test (negCoordinate S) (fun i => d i.val)).comp (bondBlock N S) =
      bondTilt N S d := by
  ext σ
  rw [ContinuousMap.comp_apply,Laplace.test_apply,bondTilt_apply,← Finset.sum_coe_sort S,
    ← Finset.sum_neg_distrib]
  apply congrArg Real.exp
  apply Finset.sum_congr rfl
  intro i _
  exact mul_neg (d i.val) (bondValue N i.val σ)

theorem readings_bondBlock_eq (hβ : 0 < β) (S : Finset LatticeBond)
    (h : ∀ d : LatticeBond → ℝ, (∀ e ∈ S, d e ∈ Set.Icc 0 β) →
      readings μ (bondTilt N S d) = readings ν (bondTilt N S d))
    (F : C(↥S → BondRange,ℝ)) :
    readings μ (F.comp (bondBlock N S)) = readings ν (F.comp (bondBlock N S)) := by
  let L := (testIntegral μ.toMeasure - testIntegral ν.toMeasure).comp
    (ContinuousMap.compCLM ℝ ℝ (bondBlock N S))
  have hL : L = 0 := by
    apply Laplace.eq_zero (F := negCoordinate S) hβ
    · intro x y hxy
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
      exact ⟨i,fun he => hi (Subtype.ext (neg_injective he))⟩
    · intro u hu
      let d := fun e : LatticeBond => if h : e ∈ S then u ⟨e,h⟩ else 0
      have he : (fun i : ↥S => d i.val) = u := by
        funext i
        simp [d,i.property]
      have hd (e) (h : e ∈ S) : d e ∈ Set.Icc 0 β := by
        simpa only [d,dite_eq_left h] using hu ⟨e,h⟩
      let G := (Laplace.test (negCoordinate S) u).comp (bondBlock N S)
      change readings μ G - readings ν G = 0
      have hg : G = bondTilt N S d := by
        have ht := laplace_bondBlock (N := N) S d
        rw [he] at ht
        exact ht
      rw [hg,h d hd,sub_self]
  exact sub_eq_zero.mp (show L F = 0 by rw [hL]; rfl)

theorem bondLaw_eq_of_tilt (hβ : 0 < β)
    (h : ∀ (S : Finset LatticeBond) (d : LatticeBond → ℝ), (∀ e ∈ S, d e ∈ Set.Icc 0 β) →
      readings μ (bondTilt N S d) = readings ν (bondTilt N S d)) :
    bondLaw μ = bondLaw ν := by
  let P (S : Finset LatticeBond) := (bondLaw ν).map (S.restrict (π := fun _ => BondRange))
  have hν : IsProjectiveLimit (α := fun _ : LatticeBond => BondRange) (bondLaw ν) P :=
    fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hν
  intro S
  have hm : Measurable (S.restrict (π := fun _ => BondRange)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  unfold P bondLaw
  rw [Measure.map_map hm (bondField N).measurable,Measure.map_map hm (bondField N).measurable]
  change μ.toMeasure.map (bondBlock N S) = ν.toMeasure.map (bondBlock N S)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (bondBlock N S).measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (bondBlock N S).measurable.aemeasurable F.continuous.aestronglyMeasurable]
  exact readings_bondBlock_eq hβ S (h S) F


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
