module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region

/-! A stationary source with local exponential moments admits all
mixed magnetic products. Every finite interior observation belongs to
the closed span of the local monomials. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Critical Filter MeasureTheory ProbabilityTheory Reference
open Stress.Shear.Net Stress.Shear.Net.Law
open QFTInfra.Foundation
open scoped Topology NNReal ENNReal

namespace Spherical

variable {μ : FieldLaw 2} {G : Reference.Source}

theorem products (h : Generates G μ) : Collision.HasProducts μ := by
  intro n f
  by_cases hn : n = 0
  · subst n
    simp
  have hX (i : Fin n) : MemLp (fun ω : Field 2 => ω (f i)) (n:ℝ≥0∞) μ.toMeasure := by
    simpa using memLp_of_mem_interior_integrableExpSet (h.interior_zero (f i)) (n:ℝ≥0)
  have hY := MemLp.fun_prod (f := fun i (ω : Field 2) => ω (f i))
    (p := fun _ => (n:ℝ≥0∞)) (s := Finset.univ) fun i _ => hX i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n),inv_one] at hY
  exact hY.integrable le_rfl

theorem exp_two (h : Generates G μ) (g : SpinTest 2) :
    ∀ᶠ t : ℝ in 𝓝 0, MemLp (fun ω : Field 2 => Real.exp (t * ω g)) 2 μ.toMeasure := by
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝 0) (𝓝 0) := by
    have h₀ : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [mul_zero] using h₀.const_mul (2:ℝ)
  filter_upwards [ht.eventually (h g)] with t he
  have hcont : Continuous (fun ω : Field 2 => Real.exp (t * ω g)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_eval_const g))
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  change Integrable (fun ω : Field 2 => Real.exp (t * ω g) ^ 2) μ.toMeasure
  have hi : Integrable (fun ω : Field 2 => Real.exp (2*t * ω g)) μ.toMeasure := he.1
  simpa only [add_mul,mul_assoc,two_mul,Real.exp_add,sq] using hi

variable {U : Set (Point 2)} {J : Type} [Fintype J] {f : J → SpinTest 2}

open Current.Lattice.Unique (regionSpace)
open Stress.Multiple.Expansion.Window (Block)

private def Supported (U : Set (Point 2)) (g : SpinTest 2) : Prop :=
  HasCompactSupport ⇑g ∧ ∀ y ∈ tsupport ⇑g, y ∈ U

omit [Fintype J] in
private theorem inside_sum (hf : ∀ i, Supported U (f i)) (a : J → ℝ) (s : Finset J) :
    Supported U (∑ i ∈ s, a i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨HasCompactSupport.zero, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨((hf i).1.smul_left (f := fun _ => a i)).add ih.1, ?_⟩
    intro y hy
    rcases tsupport_add ⇑(a i • f i) ⇑(∑ j ∈ s, a j • f j) hy with hy | hy
    · exact (hf i).2 y (tsupport_smul_subset_right (fun _ => a i) ⇑(f i) hy)
    · exact ih.2 y hy

private theorem combine (hf : ∀ i, Supported U (f i)) (L : StrongDual ℝ (J → ℝ)) :
    ∃ g : SpinTest 2, Supported U g ∧ ∀ ω : Field 2, L (fun i => ω (f i)) = ω g := by
  classical
  refine ⟨_, inside_sum hf (fun i => L (Pi.single i 1)) Finset.univ, fun ω => ?_⟩
  rw [← L.sum_comp_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L (Pi.single i (ω (f i))) = ω (L (Pi.single i 1) • f i)
  have h : Pi.single i (ω (f i)) = ω (f i) • (Pi.single i 1 : J → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem cylinder (hm : Generates G μ)
    (hf : ∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ U)
    {F : (J → ℝ) → ℝ} (hF : Measurable F)
    (hP : MemLp (fun ω => F (fun i => ω (f i))) 2 μ.toMeasure) :
    hP.toLp _ ∈ regionSpace (products hm) U := by
  have hs : ∀ i, Supported U (f i) := fun i => ⟨(hf i).1,fun _ h => (hf i).2 h⟩
  rw [regionSpace, ← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [inner_toLp]
  refine integral_zero (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
    (X := fun ω i => ω (f i)) (Measurable.of_eval fun i => (continuous_eval_const _).measurable)
    ?_ ?_ ?_ hF hP
  · intro L
    obtain ⟨g,_,he⟩ := combine hs L
    simp_rw [he]
    exact exp_two hm g
  · intro L n
    obtain ⟨g,_,he⟩ := combine hs L
    simp_rw [he]
    exact memLp_power (products hm) g n
  · intro L n
    obtain ⟨g,hg,he⟩ := combine hs L
    simp_rw [he]
    have hp := memLp_power (products hm) g n
    rw [← inner_toLp u hp, real_inner_comm]
    apply (Submodule.mem_orthogonal _ _).mp hu
    have hy : hp.toLp _ = product (products hm) (fun _ : Fin n => g) := by
      apply Lp.ext
      filter_upwards [hp.coeFn_toLp,product_ae (products hm) (fun _ : Fin n => g)]
        with ω h₁ h₂
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h₂
      exact h₁.trans h₂.symm
    rw [hy,product_component]
    refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ?_
    let b : Block := ⟨n,a,fun j => projectTest (N := 2) (a j) g⟩
    refine ⟨b,fun j => ⟨hasCompactSupport_projectTest hg.1 _,?_⟩,rfl⟩
    exact fun y h => hg.2 y (tsupport_projectTest_subset (N := 2) (a j) _ h)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
