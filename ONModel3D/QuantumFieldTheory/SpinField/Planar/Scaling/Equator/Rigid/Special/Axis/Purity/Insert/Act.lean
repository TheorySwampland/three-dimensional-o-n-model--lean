module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The operator norm of a reading that acts together with a distant matrix
contraction, for operators given by their action on later functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (level)
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction
open Recovery.Plane.Sheet.Mirror (half)
open Recovery.Plane.Sheet.Mirror.Time (Tested)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open scoped Topology ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config}

/-- An operator that plays the reading W together with a matrix contraction
across a vertical plane is bounded by the prediction of W. -/
theorem joint_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s a b : ℕ) (j : Fin 3) (m : ℤ) (side : Bool), 1 ≤ s → 16*s ≤ a → 16*s ≤ b →
      j ≠ 0 → 16*(s:ℤ) ≤ (if side then m else -m) → ∀ W : Observable, IsBoundedObservable W →
      DependsOn W (box s : Set Site) → ∀ (T T' S : Whole ν →L[ℂ] Whole ν)
        (z : Tested hν side j m T) (z' : Tested hν side j m T'),
      Plays S (a+b) (fun σ => (W (shift (lift a) σ) : ℂ) * z.value (shift (lift a) σ)) →
      Plays S.adjoint (b+a) (fun σ => (flip W (shift (lift b) σ) : ℂ) * z'.value (shift (lift b) σ)) →
      ‖S‖ ≤ C * prediction W s := by
  obtain ⟨C,hC,hw⟩ := word_bound hν ht
  refine ⟨C,hC,?_⟩
  intro s a b j m side hs ha hb hj hm W hW hd T T' S z z' hS hS'
  have hp : 0 ≤ prediction W s := by
    rw [prediction_wall hW.1]
    exact integral_nonneg fun _ => abs_nonneg _
  suffices h : ‖S‖ ^ 2 ≤ (C * prediction W s) ^ 2 from
    (sq_le_sq₀ (norm_nonneg S) (mul_nonneg hC.le hp)).mp h
  refine norm_of_powers (E := Whole ν) S factors_total (sq_nonneg _) ?_
  rintro _ ⟨F,rfl⟩
  let v := F.on (· ∈ half (!side) j m)
  let u := F.on (· ∉ half (!side) j m)
  obtain ⟨K,hK⟩ := (IsBoundedObservable.of_continuous (F.on_continuous (· ∈ half (!side) j m))).2
  obtain ⟨L,hL⟩ := (IsBoundedObservable.of_continuous (F.on_continuous (· ∉ half (!side) j m))).2
  refine ⟨L*K,fun k => ?_⟩
  obtain ⟨R,g,e,hg,hgd,hR,hlim,he,hpred⟩ := read_approx ν hs hW hd
  have hu : Continuous u := F.on_continuous _
  have hzm (i : ℕ) : Measurable (piece z'.value z.value i) := by
    unfold piece
    split
    · exact z'.side.mono (observed_le 2 _) le_rfl
    · exact z.side.mono (observed_le 2 _) le_rfl
  have hzb (i : ℕ) : Recovery.Plane.Sheet.Mirror.Time.Bounded (piece z'.value z.value i) := by
    unfold piece
    split
    · exact z'.bounded
    · exact z.bounded
  have hΦm : Measurable (matrices z' z a b k u) :=
    ((Complex.measurable_ofReal.comp hu.measurable).mul (Finset.measurable_fun_prod _ fun i _ =>
      (hzm i).comp (continuous_shift _).measurable)).mul
        (Complex.measurable_ofReal.comp (hu.comp (continuous_shift _)).measurable)
  have hΦb : Recovery.Plane.Sheet.Mirror.Time.Bounded (matrices z' z a b k u) := by
    refine ((Factors.complex_bounded hu).mul ?_).mul ((Factors.complex_bounded hu).comp _)
    choose B hB using hzb
    refine ⟨∏ i ∈ Finset.range (2*k), B i,fun σ => ?_⟩
    rw [word,norm_prod]
    gcongr with i
    exact hB i _
  have hl := readings_limit (a := a) (b := b) hν hg hR hlim (F.on_continuous (· ∈ half (!side) j m))
    hΦm hΦb k
  have hr : Tendsto (fun l => (L*K)^2 * ((C * (prediction W s + e l))^2)^k) atTop
      (𝓝 ((L*K)^2 * ((C * (prediction W s + 0))^2)^k)) :=
    (((((he.const_add _).const_mul C).pow 2).pow k)).const_mul _
  rw [add_zero] at hr
  have hb' := le_of_tendsto_of_tendsto' hl.norm hr fun l => by
    refine (side_bound hj z' z hw hs ha hb hm (hg l) (hgd l) F hK hL k).trans ?_
    have h₀ : 0 ≤ prediction (g l) s := by
      rw [prediction_wall (hg l).measurable]
      exact integral_nonneg fun _ => abs_nonneg _
    have h₁ := hpred l
    gcongr
  have hV : Measurable fun σ => (F.value σ : ℂ) :=
    Complex.measurable_ofReal.comp F.value_continuous.measurable
  have hVd : Measurable[observed 2 (level 0 0)] fun σ => (F.value σ : ℂ) :=
    measurable_observed hV fun σ τ h => congrArg Complex.ofReal
      (Finset.prod_congr rfl fun i _ => F.depends i fun w hw => h w (by
        rw [Set.mem_singleton_iff.mp hw]
        exact F.plane i))
  have hi := power_inner (P := fun τ => (flip W τ : ℂ) * z'.value τ)
    (Q := fun τ => (W τ : ℂ) * z.value τ) hS' hS hVd hV (Factors.complex_bounded F.value_continuous) k
  change ‖inner ℂ (F.vector ν) (((S.adjoint * S)^k) (F.vector ν))‖ ≤ _
  refine le_of_eq_of_le (congrArg norm (hi.trans (integral_congr_ae (.of_forall fun σ => ?_)))) hb'
  have hpiece (i : ℕ) (τ : Config) : piece (fun τ => (flip W τ : ℂ) * z'.value τ)
      (fun τ => (W τ : ℂ) * z.value τ) i τ = (part W i τ : ℂ) * piece z'.value z.value i τ := by
    by_cases h : Even i <;> simp [part,piece,h]
  have hs₀ (τ : Config) : (F.value τ : ℂ) = (v τ : ℂ) * (u τ : ℂ) := by
    rw [F.split (· ∈ half (!side) j m) τ,Complex.ofReal_mul]
  simp only [word,hpiece,Finset.prod_mul_distrib,hs₀,map_mul,Complex.conj_ofReal,matrices,readings]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
