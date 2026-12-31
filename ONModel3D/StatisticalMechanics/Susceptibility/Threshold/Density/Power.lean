module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window

/-! A single power of a single real spin test detects a nonzero exterior
pairing. The finite-dimensional moment argument allows arbitrary signs in
that test and does not assume that the limiting law is scale invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density

open QuantumFieldTheory.SpinField Planar Planar.Scaling Thermal
open Critical Critical.Interaction Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Planar.Recovery.Strong
open Planar.Stress.Shear.Net.Law (integral_mul_eq_zero memLp_power memLp_exp inner_toLp)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {a r : ℝ} {Y : Bond.Test} {w : Bond.Magnetic Q}

def Outer (a : ℝ) (g : SpinTest 2) : Prop :=
  HasCompactSupport ⇑g ∧ ∀ x, radius x ≤ a → g x = 0

private theorem combine {J : Type} [Fintype J] {f : J → SpinTest 2}
    (hf : ∀ i, Outer a (f i)) (L : StrongDual ℝ (J → ℝ)) :
    ∃ g : SpinTest 2, Outer a g ∧ ∀ ω : Field 2, L (fun i => ω (f i)) = ω g := by
  classical
  let c (i : J) := L (Pi.single i 1)
  have h (s : Finset J) : Outer a (∑ i ∈ s, c i • f i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨HasCompactSupport.zero,by simp⟩
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj]
      refine ⟨((hf j).1.smul_left (f := fun _ => c j)).add ih.1,fun x hx => ?_⟩
      change c j • f j x + (∑ i ∈ t, c i • f i) x = 0
      rw [(hf j).2 x hx,ih.2 x hx,smul_zero,zero_add]
  refine ⟨_,h Finset.univ,fun ω => ?_⟩
  rw [← L.sum_comp_single,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Pi.single i (ω (f i)) = ω (f i) • (Pi.single i 1 : J → ℝ) := by
    rw [← Pi.single_smul,smul_eq_mul,mul_one]
  change L (Pi.single i (ω (f i))) = ω (c i • f i)
  rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def power (hQ : Collision.HasProducts Q) (g : SpinTest 2) (k : ℕ) : Bond.Magnetic Q :=
  (memLp_power hQ g k).toLp _

private theorem cylinder_zero (hQ : FirstZero.RegularLaw Q)
    (hz : ∀ g, Outer a g → ∀ k, ⟪w,power hQ.products g k⟫_ℝ = 0)
    {Z : Field 2 → ℝ} (hZ : Exterior.Cylinder {x | a < radius x} Z) :
    ⟪w,(hZ.memLp Q.toMeasure).toLp Z⟫_ℝ = 0 := by
  rw [inner_toLp]
  obtain ⟨s,P,rfl⟩ := hZ
  let f (i : ↥s) := i.val.val
  have hf (i : ↥s) : Outer a (f i) := by
    refine ⟨i.val.property.1,fun x hx => ?_⟩
    by_contra hn
    exact hx.not_gt (i.val.property.2 (subset_tsupport ⇑(f i) hn))
  refine integral_mul_eq_zero (Lp.stronglyMeasurable w).measurable (Lp.memLp w)
    (X := fun ω i => ω (f i)) (Measurable.of_eval fun _ => (continuous_eval_const _).measurable)
    ?_ ?_ ?_ P.continuous.measurable ((show Exterior.Cylinder _ _ from ⟨s,P,rfl⟩).memLp _)
  · intro L
    obtain ⟨g,hg,he⟩ := combine hf L
    simp_rw [he]
    exact memLp_exp hQ hg.1
  · intro L k
    obtain ⟨g,_,he⟩ := combine hf L
    simp_rw [he]
    exact memLp_power hQ.products g k
  · intro L k
    obtain ⟨g,hg,he⟩ := combine hf L
    simp_rw [he]
    exact (inner_toLp w (memLp_power hQ.products g k)).symm.trans (hz g hg k)

theorem exists_power (hQ : FirstZero.RegularLaw Q)
    (hr : 0 < r) (ha : a < r) (hY : Bond.Single.Outside r Y)
    (hw : ⟪w,Bond.probe Q Y⟫_ℝ ≠ 0) :
    ∃ (g : SpinTest 2) (k : ℕ), Outer a g ∧ ⟪w,power hQ.products g k⟫_ℝ ≠ 0 := by
  by_contra! hz
  apply hw
  let V := {v : Bond.Magnetic Q | ⟪w,v⟫_ℝ = 0}
  have hclosed : IsClosed V := isClosed_eq (continuous_const.inner (𝕜 := ℝ) continuous_id)
    continuous_const
  suffices Bond.probe Q Y ∈ closure V by rwa [hclosed.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  have hy : MemLp Y 2 Q.toMeasure := MemLp.of_bound Y.continuous.aestronglyMeasurable
    ‖Y‖ (.of_forall Y.norm_coe_le_norm)
  obtain ⟨Z,hZ,h⟩ := Exterior.dense Q (exterior_measurable hr ha hY) hy (sq_pos_of_pos he)
  let v := (hZ.memLp Q.toMeasure).toLp Z
  refine ⟨v,cylinder_zero hQ (fun g hg k => hz g k hg) hZ,?_⟩
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 he.le (lt_of_eq_of_lt ?_ h)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Bond.probe Q Y) v,
    BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ Y,
    (hZ.memLp Q.toMeasure).coeFn_toLp] with ω hω h₁ h₂
  rw [hω,Pi.sub_apply,Bond.probe,h₁,show v ω = Z ω from h₂,real_inner_self_eq_norm_sq,
    Real.norm_eq_abs,sq_abs]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density
end
