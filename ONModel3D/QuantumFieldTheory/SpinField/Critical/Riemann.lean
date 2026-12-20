module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
public import NonzeroQFT.EuclideanCutoff
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The grid-cell argument of NonzeroQFT.JointMeasureRiemann for complex
integrands dominated by a real Schwartz window. Compact support is not
needed for the Fourier sums in os/field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory Set QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite latticePoint norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {a : ℕ → Spacing} {F : Point 2 → ℂ}

theorem measurable_translationSite (b : Spacing) :
    Measurable (translationSite b.val) := by
  unfold translationSite
  fun_prop

theorem continuous_latticePoint (b : Spacing) : Continuous (latticePoint b.val) :=
  continuous_of_discreteTopology

def cell (b : Spacing) (z : Site) : Set (Point 2) :=
  translationSite b.val ⁻¹' {z}

theorem volume_cell (b : Spacing) (z : Site) : (volume (cell b z)).toReal = b.val^3 := by
  have he : cell b z = univ.pi (fun i =>
      Ico (latticePoint b.val z i) (latticePoint b.val z i + b.val)) := by
    ext x
    simp only [cell,mem_preimage,mem_singleton_iff,mem_univ_pi,mem_Ico,funext_iff,translationSite,latticePoint,
      Int.floor_eq_iff,le_div_iff₀ b.property,div_lt_iff₀ b.property,add_mul,one_mul]
    simp only [mul_comm b.val]
  have hle : latticePoint b.val z ≤ fun i => latticePoint b.val z i + b.val :=
    fun _ => le_add_of_nonneg_right b.property.le
  rw [he,Real.volume_pi_Ico_toReal hle]
  simp

theorem integral_grid (b : Spacing)
    (hi : Integrable fun x => F (latticePoint b.val (translationSite b.val x))) :
    (∫ x, F (latticePoint b.val (translationSite b.val x))) =
      ∑' z : Site, b.val^3 • F (latticePoint b.val z) := by
  let u (x) := F (latticePoint b.val (translationSite b.val x))
  have hm (z) : MeasurableSet (cell b z) :=
    (measurableSet_singleton z).preimage (measurable_translationSite b)
  have hd : Pairwise (fun z w => Disjoint (cell b z) (cell b w)) :=
    fun _ _ h => pairwiseDisjoint_fiber (translationSite b.val) univ (mem_univ _) (mem_univ _) h
  have hu : ⋃ z, cell b z = univ := by
    ext x
    exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨translationSite b.val x,rfl⟩⟩
  calc
    (∫ x, u x) = ∫ x in ⋃ z, cell b z, u x := by rw [hu, Measure.restrict_univ]
    _ = ∑' z, ∫ x in cell b z, u x := integral_iUnion hm hd hi.integrableOn
    _ = _ := by
      apply tsum_congr
      intro z
      have hc : EqOn u (fun _ => F (latticePoint b.val z)) (cell b z) := by
        intro x hx
        change translationSite b.val x = z at hx
        simp only [u,hx]
      rw [setIntegral_congr_fun (hm z) hc,setIntegral_const,Measure.real_def,volume_cell]

def gridBound (f : RealTest) (x : Point 2) : ℝ :=
  ((1 + ‖x‖)^4)⁻¹ * (2^4 * (2^4 * testSize f))

theorem integrable_gridBound (f : RealTest) : Integrable (gridBound f) := by
  have h : Integrable (fun x : Point 2 => (1 + ‖x‖) ^ (-(4:ℝ))) :=
    integrable_one_add_norm (by simp [Point]; norm_num)
  have he (x : Point 2) : (1 + ‖x‖) ^ (-(4:ℝ)) = ((1 + ‖x‖)^4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  simp only [he] at h
  exact h.mul_const _

theorem grid_le (f : RealTest) (hF : ∀ x, ‖F x‖ ≤ ‖f x‖)
    {b : Spacing} (hb : b.val ≤ 1) (x : Point 2) :
    ‖F (latticePoint b.val (translationSite b.val x))‖ ≤ gridBound f x := by
  let y := latticePoint b.val (translationSite b.val x)
  have hxy : ‖x-y‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact (norm_latticePoint_translationSite_sub_le b.property x).trans hb
  have hh : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
    linarith [norm_le_norm_sub_add x y,norm_nonneg y]
  have hs : (1 + ‖y‖)^4 * ‖f y‖ ≤ 2^4 * testSize f := by
    simpa [testSize] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl f y
  apply (hF y).trans
  rw [gridBound,le_inv_mul_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 4)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

theorem tendsto_grid (ha : Vanishing a) (hc : Continuous F)
    (f : RealTest) (hF : ∀ x, ‖F x‖ ≤ ‖f x‖) :
    Tendsto (fun j => ∑' z : Site, (a j).val^3 • F (latticePoint (a j).val z))
      atTop (𝓝 (∫ x, F x)) := by
  let u (j : ℕ) (x : Point 2) := F (latticePoint (a j).val (translationSite (a j).val x))
  have hm (j) : AEStronglyMeasurable (u j) volume :=
    (hc.measurable.comp ((continuous_latticePoint (a j)).measurable.comp
      (measurable_translationSite (a j)))).aestronglyMeasurable
  have hb : ∀ᶠ j in atTop, ∀ x, ‖u j x‖ ≤ gridBound f x :=
    (Tendsto.eventually_le_const zero_lt_one ha).mono fun _ hj => grid_le f hF hj
  have ht (x) : Tendsto (fun j => u j x) atTop (𝓝 (F x)) := by
    apply (hc.tendsto x).comp
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun j => norm_latticePoint_translationSite_sub_le (a j).property x) ha
  have hlim : Tendsto (fun j => ∫ x, u j x) atTop (𝓝 (∫ x, F x)) :=
    tendsto_integral_filter_of_dominated_convergence (gridBound f) (Eventually.of_forall hm)
      (hb.mono fun _ hj => Eventually.of_forall hj) (integrable_gridBound f)
      (Eventually.of_forall ht)
  apply hlim.congr'
  filter_upwards [hb] with j hj
  exact integral_grid (a j) ((integrable_gridBound f).mono' (hm j) (Eventually.of_forall hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
