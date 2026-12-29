module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Continuity.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Motion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-! At radii tending to one, scaling converges strongly on the physical
field. The supports of a compact word stay in one compact set. Its
pairing with the original word converges by the moment formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Critical.Interaction MeasureTheory Filter Stress
open Current.Lattice.Unique (exists_plateau)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_apply placeTest_support placeTest_compact)
open Stress.Shear.Net.Window (raw mass moment density)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open QFTInfra.Foundation
open Thermal.Bond.Single (action preserves field reciprocalScale)
open Equator.Rigid (normalizedLaw normalizedKernel)

include s in
theorem scales : Scales (normalizedLaw Q) Δ :=
  Selection.Meet.Restart.scales s.normalized

private theorem scale_raw (r : Spacing) (a : Block) :
    action (scales s) r (raw s.regular.products a) =
      raw s.regular.products (a.place Δ r 0) := by
  have hp := preserves (scales s) r
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp (Shear.Net.Law.product_ae s.regular.products
    a.tests)).trans ?_
  filter_upwards [Shear.Net.Law.product_ae s.regular.products (a.place Δ r 0).tests] with ω hω
  refine Eq.trans ?_ hω.symm
  refine Finset.prod_congr rfl fun i _ => ?_
  change r.val ^ (Δ-3) * ω (Dilation.pull (reciprocalScale r)
    (componentTest (N := 2) (a.l i) (a.f i))) =
    ω (componentTest (N := 2) (a.l i) (placeTest Δ r 0 (a.f i)))
  rw [← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change r.val ^ (Δ-3) • (a.f i (r.val⁻¹ • x) • EuclideanSpace.single (a.l i) (1:ℝ)) =
    placeTest Δ r 0 (a.f i) x • EuclideanSpace.single (a.l i) (1:ℝ)
  rw [placeTest_apply,sub_zero,smul_smul]
  rfl

private theorem scale_majorant (Δ : ℝ) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧
      ∀ r : Spacing, r.val ≤ 2 → r.val ^ (Δ - 3) ≤ 2 → ∀ y,
        |placeTest Δ r 0 f y| ≤ g y := by
  let A := (fun z : ℝ × Point 2 => z.1 • z.2 + 0) ''
    (Set.Icc (0:ℝ) 2 ×ˢ tsupport ⇑f)
  have hA : IsCompact A := (isCompact_Icc.prod hf.isCompact).image (by fun_prop)
  obtain ⟨g,hg,-,hg₀,-,hg₁⟩ := exists_plateau hA isOpen_univ (Set.subset_univ A)
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuous f.continuous
  have hn : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨(2*C) • g,hg.comp_left (g := fun z : ℝ => 2*C*z) (mul_zero _),
    fun r hr hp y => ?_⟩
  change _ ≤ 2*C*g y
  by_cases hy : y ∈ A
  · rw [hg₁.self_of_nhdsSet y hy,mul_one,placeTest_apply,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg r.property.le _)]
    exact mul_le_mul hp (hC _) (abs_nonneg _) (by norm_num)
  have he : placeTest Δ r 0 f y = 0 := by
    by_contra hne
    obtain ⟨u,hu,rfl⟩ := placeTest_support Δ r 0 hf (subset_tsupport _ hne)
    exact hy ⟨(r.val,u),⟨⟨r.property.le,hr⟩,hu⟩,rfl⟩
  rw [he,abs_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) hn) (hg₀ _)

variable {a : ℕ → Spacing} (ha : Tendsto (fun n => (a n).val) atTop (𝓝 1))
include ha

private theorem raw_limit (b : Block) (hb : b.compact) :
    Tendsto (fun n => action (scales s) (a n) (raw s.regular.products b)) atTop
      (𝓝 (raw s.regular.products b)) := by
  have hp : Tendsto (fun n => (a n).val ^ (Δ-3)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using ha.rpow_const (p := Δ-3) (Or.inl one_ne_zero)
  have htest (i) (y : Point 2) :
      Tendsto (fun n => placeTest Δ (a n) 0 (b.f i) y) atTop (𝓝 (b.f i y)) := by
    have ht := (ha.inv₀ one_ne_zero).smul (tendsto_const_nhds (x := y))
    rw [inv_one,one_smul] at ht
    simp only [placeTest_apply,sub_zero]
    change Tendsto (fun n => (a n).val ^ (Δ-3) * b.f i ((a n).val⁻¹ • y)) atTop _
    simpa only [one_mul,Function.comp_apply] using hp.mul (((b.f i).continuous.tendsto y).comp ht)
  choose g hg hgb using fun i : Fin b.n => scale_majorant Δ (hb i)
  let f (r : Spacing) (i : Fin b.n) := placeTest Δ r 0 (b.f i)
  have hf (r : Spacing) (i) : HasCompactSupport ⇑(f r i) := placeTest_compact Δ r 0 (hb i)
  let X := raw s.regular.products b
  have hinner (r : Spacing) : ⟪action (scales s) r X,X⟫ =
      ∫ p, density (normalizedKernel Q) b.l (f r) b.l b.f p := by
    unfold X
    rw [scale_raw s]
    exact (moment s.regular.products s.moments b.l (hf r) b.l hb).2.symm
  have hlim : Tendsto (fun n => ⟪action (scales s) (a n) X,X⟫) atTop (𝓝 ⟪X,X⟫) := by
    simp only [hinner]
    have hself : ⟪X,X⟫ = ∫ p, density (normalizedKernel Q) b.l b.f b.l b.f p :=
      (moment s.regular.products s.moments b.l hb b.l hb).2.symm
    rw [hself]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => ‖density (normalizedKernel Q) b.l g b.l b.f p‖)
      (Eventually.of_forall fun n =>
        (moment s.regular.products s.moments b.l (hf (a n)) b.l hb).1.aestronglyMeasurable)
      ?_ (moment s.regular.products s.moments b.l hg b.l hb).1.norm
      (Eventually.of_forall fun p => ?_)
    · filter_upwards [ha.eventually (ge_mem_nhds one_lt_two),
        hp.eventually (ge_mem_nhds one_lt_two)] with j hj hj'
      refine Eventually.of_forall fun p => ?_
      simp only [density,norm_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (norm_nonneg _)
      simp only [mass,Real.norm_eq_abs,Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ =>
        (hgb i (a j) hj hj' (p.1 i)).trans (le_abs_self _)
    · simp only [density]
      refine Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
      exact tendsto_finsetProd _ fun i _ => htest i _
  have hsq : Tendsto (fun n => ‖action (scales s) (a n) X - X‖ ^ 2) atTop (𝓝 0) := by
    have ht := (hlim.const_mul 2).const_sub (2 * ‖X‖ ^ 2)
    rw [real_inner_self_eq_norm_sq,sub_self] at ht
    refine ht.congr fun n => ?_
    rw [norm_sub_sq_real,LinearIsometry.norm_map]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt

theorem strong_scale (F : Radial.Ambient Q) :
    Tendsto (fun n => action (scales s) (a n) F) atTop (𝓝 F) :=
  strong_of_raw s (fun n => action (scales s) (a n)) (raw_limit s ha) F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
