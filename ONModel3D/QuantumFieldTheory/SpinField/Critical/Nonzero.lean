module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reflected
import IsingI.WickTwo
import IsingI.OrderedTests
import IsingI.Boundary

/-! Test a single component word in the common Wick relation.
A positive reflected covariance gives a nonzero real-time two-point
distribution. No uniqueness assertion for the joint reconstruction is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (reflectTest reflectTest_apply)
open StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
  {μ : FieldLaw N} {S : MomentFamily N} {W : JointDistribution 2 (Fin N)}

/-- A zero boundary value annihilates every ordered Euclidean test
with the very same component word. -/
theorem IsJointWickPair.zero_of_ordered (hw : IsJointWickPair S W)
    {n : ℕ} {l : Fin n → Fin N} (hz : W n l = 0) (g : Test 2 n)
    (hs : tsupport ⇑g ⊆ orderedPositiveTimeRegion 2 n) : S n l g = 0 := by
  obtain ⟨K,hK,_,hb,he⟩ := hw n l
  rw [hz] at hb
  have hzero := IsingI.eq_zero_of_boundary_zero hK hb
  have heq := (he ⟨g, IsingI.vanishesOnDiagonal_of_ordered hs⟩).2
  refine heq.trans (integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_))
  change K (wickRotate x) * g x = 0
  by_cases hx : g x = 0
  · rw [hx,mul_zero]
  · exact mul_eq_zero_of_left (hzero _ (IsingI.wickRotate_mem_forwardTube
      (hs (subset_tsupport _ hx)))) _

/-- Translation moves the whole reflected product into the ordered
positive-time region. This excludes a pure contact contribution. -/
theorem wick_two_ne_zero (hm : RepresentsMoments μ S) (hos : IsOSMultiplet S)
    (hw : IsJointWickPair S W) (i : Fin N) (f : RealTest) (hc : HasCompactSupport ⇑f)
    (ht : tsupport ⇑f ⊆ {x | 0 < x 0})
    (hp : 0 < ∫ ω, ω (componentTest i (reflectTest f)) * ω (componentTest i f) ∂μ.toMeasure) :
    W 2 (fun _ => i) ≠ 0 := by
  obtain ⟨_,t,he,hmt⟩ := hm 2 (fun _ => i) ![reflectTest f,f]
  have href : ConstructiveQFT.OsterwalderSchraderAxiom.timeReflection 2 =
      QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 := rfl
  have ht' (x : Config 2 2) : t x =
      (f (QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (x 0)) * f (x 1) : ℝ) := by
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      reflectTest_apply, href] using he x
  obtain ⟨a,g,hg,hs⟩ := IsingI.ordered_translate_reflected_product f hc ht t ht'
  have hmg : S 2 (fun _ => i) g = S 2 (fun _ => i) t := by
    apply hos.euclidean _ _ 1 a (by simp)
    simpa only [Matrix.one_mulVec] using hg
  intro hz
  have h := hw.zero_of_ordered hz g hs
  rw [hmg, hmt, Complex.ofReal_eq_zero] at h
  apply hp.ne'
  simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

theorem IsSpinLimit.nonzero_of_record (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (hc : HasCubicTwoPoint ν)
    {r : ℕ → ℕ} (hr : StrictMono r) (hp : ∀ j, 0 < r j)
    (hd : ∀ j, susceptibility ν (r j/2) ≤ (3/4) * susceptibility ν (r j))
    (hl : IsSpinLimit ν F (fun j => reciprocal (r j) (hp j)) μ S W) :
    HasNonzeroTwoPoint W := by
  obtain ⟨f,hfc,hft,hpos⟩ := positive_reflected_limit hs ht hF hc hr hp hd hl.convergence
  exact fun i => wick_two_ne_zero hl.moments hl.os hl.wick i f hfc hft (hpos i)

/-- The all-mesh conclusion can be used on record meshes. Its further
strict subsequence retains the records, yielding nonzero two-point
distributions for all components in one reconstruction. -/
theorem exists_nonzero_of_meshes (hν : IsCriticalSpinState ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (hc : HasCubicTwoPoint ν)
    (hχ : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c * n ≤ susceptibility ν n)
    (hmesh : ∀ a : ℕ → Spacing, Vanishing a →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
        StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ S W) :
    ∃ (a : ℕ → Spacing) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
      IsSpinLimit ν F a μ S W ∧ HasNonzeroTwoPoint W := by
  obtain ⟨c,hc',hχ'⟩ := hχ
  obtain ⟨r,hr,hp,hd⟩ := exists_half_drop (susceptibility ν) (susceptibility_pos hg)
    (unbounded_sq_ratio hc' hχ')
  obtain ⟨k,μ,S,W,hk,hl⟩ := hmesh _ (vanishing_reciprocal hr hp)
  exact ⟨_,μ,S,W,hl,hl.nonzero_of_record hν.symmetric hν.stationary hF hc
    (hr.comp hk) (fun j => hp (k j)) (fun j => hd (k j))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
