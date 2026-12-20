module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed
public import Mathlib.Order.Filter.Curry
import ONModel3D.StatisticalMechanics.Cylinder

/-! Joint Euclidean functionals at finite spatial cutoff, and their
iterated convergence on products of real one-point tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
  {n : ℕ}

def jointWeight (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (l : Fin n → Fin N) (z : Fin n → Site) : ℝ :=
  (amplitude ν (meshRadius a))^n * spinMoment ν l z

def jointPoint (a : Spacing) (z : Fin n → Site) : Config 2 n :=
  fun i => latticePoint a.val (z i)

theorem HasPositiveSpinMoments.jointWeight_nonneg (h : HasPositiveSpinMoments ν)
    (a : Spacing) (l : Fin n → Fin N) (z : Fin n → Site) : 0 ≤ jointWeight ν a l z :=
  mul_nonneg (pow_nonneg (amplitude_pos h.twoPoint_nonneg (meshRadius_pos _)).le _) (h n l z)

/-- Include repeated locations. An insertion is indexed by its position
in the word, even when its site and label coincide with earlier ones. -/
def jointSum (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (S : Finset Site) (l : Fin n → Fin N) : Test 2 n →ₗ[ℂ] ℂ where
  toFun f := ∑ z : Fin n → ↥S, (jointWeight ν a l (fun i => (z i).val) : ℂ) *
    f (jointPoint a (fun i => (z i).val))
  map_add' f g := by simp only [add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem jointSum_apply (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (S : Finset Site) (l : Fin n → Fin N) (f : Test 2 n) :
    jointSum ν a S l f =
      ∑ z : Fin n → ↥S, (jointWeight ν a l (fun i => (z i).val) : ℂ) *
        f (jointPoint a (fun i => (z i).val)) := rfl

/-- General real weights suffice for this identity. They may be decay
envelopes as well as genuine test functions. -/
theorem weighted_product_eq_joint (ν : ProbabilityMeasure (SpinConfiguration N))
    (a : Spacing) (S : Finset Site) (l : Fin n → Fin N) (w : Fin n → Point 2 → ℝ) :
    (∫ σ, ∏ j, weightedSpin S (fun x => amplitude ν (meshRadius a) *
      w j (latticePoint a.val x)) σ (l j) ∂ν.toMeasure) =
      ∑ z : Fin n → ↥S, jointWeight ν a l (fun i => (z i).val) *
        ∏ j, w j (jointPoint a (fun i => (z i).val) j) := by
  rw [integral_product_weightedSpin]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib, Fin.prod_const, jointWeight, mul_right_comm]
  rfl

theorem jointSum_tensor (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (S : Finset Site) (l : Fin n → Fin N) (f : Fin n → RealTest) (t : Test 2 n)
    (he : ∀ x, t x = (∏ j, f j (x j) : ℝ)) :
    jointSum ν a S l t = Complex.ofReal
      (∫ σ, ∏ j, cutoff ν a (l j) (f j) S σ ∂ν.toMeasure) := by
  have h := weighted_product_eq_joint ν a S l (fun j => f j)
  simp only [jointSum_apply, he]
  exact (congrArg Complex.ofReal h).trans (by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]) |>.symm

/-- The inner limit removes a centered cubic cutoff, and the outer
limit runs along the already selected mesh. The cubes are invariant
under every coordinate reflection. -/
def jointFilter : Filter (ℕ × ℕ) :=
  (atTop : Filter ℕ).curry (atTop : Filter ℕ)

theorem box_tendsto : Tendsto box atTop atTop :=
  tendsto_atTop.mpr StatisticalMechanics.eventually_subset_box

instance : jointFilter.NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have hfalse : ∀ᶠ _ in jointFilter, False := by simp [h]
  rw [jointFilter, eventually_curry_iff] at hfalse
  obtain ⟨_,he⟩ := hfalse.exists
  exact he.exists.choose_spec

theorem tendsto_jointSum_tensor (hF : IsLatticeField (varianceUnit ν hg) F)
    {a : ℕ → Spacing} {μ : FieldLaw N}
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (l : Fin n → Fin N) (f : Fin n → RealTest) (t : Test 2 n)
    (he : ∀ x, t x = (∏ j, f j (x j) : ℝ)) :
    Tendsto (fun p => jointSum ν (a p.1) (box p.2) l t) jointFilter
      (𝓝 (mixedMoment μ (fun j => componentTest (l j) (f j)) : ℂ)) := by
  have ht := (hl.2 n (fun j => componentTest (l j) (f j))).2.2
  simp only [hF.mixedMoment_map] at ht
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  refine tendsto_iff_forall_eventually_mem.mpr fun U hU => ?_
  obtain ⟨V,hVU,hV,hopen⟩ := mem_nhds_iff.mp hU
  rw [jointFilter, eventually_curry_iff]
  filter_upwards [hlim (hV.mem_nhds hopen)] with k hk
  have hinner := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_cutoff_product hF (a k) l f).comp box_tendsto)
  filter_upwards [hinner (hV.mem_nhds hk)] with r hS
  rw [jointSum_tensor ν (a k) (box r) l f t he]
  exact hVU hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
