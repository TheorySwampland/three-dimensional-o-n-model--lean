module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! A finite table of windows generates local square-integrable observations.
The proof uses the moment bounds on compact spin tests and requires no
continuity of the readout or smoothness of its likelihood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation

variable {μ : FieldLaw 2} {x : Point 2} {r : ℝ} {J : Type} [Fintype J]
    {f : J → SpinTest 2}

theorem integrable_power (hm : HasProducts μ) (g : SpinTest 2) (n : ℕ) :
    Integrable (fun ω => (ω g)^n) μ.toMeasure := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hm n (fun _ => g)

theorem memLp_power (hm : HasProducts μ) (g : SpinTest 2) (n : ℕ) :
    MemLp (fun ω => (ω g)^n) 2 μ.toMeasure := by
  refine (memLp_two_iff_integrable_sq ((continuous_eval_const g).pow n).aestronglyMeasurable).mpr ?_
  change Integrable (fun ω => ((ω g)^n)^2) μ.toMeasure
  simpa only [pow_mul] using integrable_power hm g (n*2)

theorem memLp_exp (hm : RegularLaw μ) {g : SpinTest 2} (hg : HasCompactSupport ⇑g) :
    MemLp (fun ω => Real.exp |ω g|) 2 μ.toMeasure := by
  rw [memLp_two_iff_integrable_sq (continuous_eval_const g).abs.rexp.aestronglyMeasurable]
  have ht := Identify.integrable_eval hm g hg 2
  simp only [abs_mul, abs_of_pos (zero_lt_two : (0:ℝ) < 2)] at ht
  simpa only [two_mul, Real.exp_add, sq] using ht

omit [Fintype J] in
private theorem inside_sum (hf : ∀ i, Inside x r (f i)) (a : J → ℝ) (s : Finset J) :
    Inside x r (∑ i ∈ s, a i • f i) := by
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

private theorem projection (hf : ∀ i, Inside x r (f i)) (L : StrongDual ℝ (J → ℝ)) :
    ∃ g : SpinTest 2, Inside x r g ∧ ∀ ω : Field 2, L (fun i => ω (f i)) = ω g := by
  classical
  refine ⟨_, inside_sum hf (fun i => L (Pi.single i 1)) Finset.univ, fun ω => ?_⟩
  rw [← L.sum_comp_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L (Pi.single i (ω (f i))) = ω (L (Pi.single i 1) • f i)
  have h : Pi.single i (ω (f i)) = ω (f i) • (Pi.single i 1 : J → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem inner_toLp (u : Space μ) {Y : Field 2 → ℝ} (h : MemLp Y 2 μ.toMeasure) :
    ⟪u, h.toLp Y⟫_ℝ = ∫ ω, u ω * Y ω ∂μ.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with ω he
  rw [he, Real.inner_apply]

/-- Every square-integrable reading of a finite table uses only the
local magnetic space of any ball containing its windows. -/
theorem local_mem (hm : RegularLaw μ) (hf : ∀ i, Inside x r (f i))
    {F : (J → ℝ) → ℝ} (hF : Measurable F)
    (hP : MemLp (fun ω => F (fun i => ω (f i))) 2 μ.toMeasure) :
    hP.toLp _ ∈ localSpace μ x r := by
  rw [localSpace, ← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [inner_toLp]
  refine integral_mul_eq_zero (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
    (X := fun ω i => ω (f i)) (Measurable.of_eval fun i => (continuous_eval_const _).measurable)
    ?_ ?_ ?_ hF hP
  · intro L
    obtain ⟨g,hg,he⟩ := projection hf L
    simp_rw [he]
    exact memLp_exp hm hg.1
  · intro L n
    obtain ⟨g,_,he⟩ := projection hf L
    simp_rw [he]
    exact memLp_power hm.products g n
  · intro L n
    obtain ⟨g,hg,he⟩ := projection hf L
    simp_rw [he]
    have hp := memLp_power hm.products g n
    rw [← inner_toLp u hp, real_inner_comm]
    refine (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ?_)
    refine ⟨n, fun _ => g, fun _ => hg, ?_⟩
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hp.coeFn_toLp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
