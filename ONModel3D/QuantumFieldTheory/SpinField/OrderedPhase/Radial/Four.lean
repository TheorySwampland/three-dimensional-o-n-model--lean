module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment
public import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Measure.Prod

/-! The two circular factors in continuity/small.md, lines 25 and 35,
and embedding/association/rank.md, lines 96–98. The first plane uses
coordinates 0 and 2. The second plane uses coordinates 1 and 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical (planeRotation)
open Critical.AngularCharge (coord_rotation planeRotation_other)
open Critical.Charge (coord continuous_coord)
open scoped unitInterval

def fourCoord (s : Spin 4) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((s.val 0, s.val 2), (s.val 1, s.val 3))

theorem continuous_fourCoord : Continuous fourCoord := by
  have hc (i : Fin (4 : ℕ+)) : Continuous (fun s : Spin 4 => s.val i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal
  exact ((hc 0).prodMk (hc 2)).prodMk ((hc 1).prodMk (hc 3))

theorem four_norm (s : Spin 4) :
    ‖coord 0 2 s‖^2 + ‖coord 1 3 s‖^2 = 1 := by
  have hs : (∑ i : Fin 4, (s.val i)^2) = 1 := by
    exact (EuclideanSpace.real_norm_sq_eq s.val).symm.trans
      ((congrArg (fun t : ℝ => t^2) (norm_eq_of_mem_sphere s)).trans (one_pow 2))
  rw [Fin.sum_univ_four] at hs
  have he (i j : Fin (4 : ℕ+)) : ‖coord i j s‖^2 = (s.val i)^2 + (s.val j)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [coord, sq]
  rw [he, he, add_add_add_comm, ← add_assoc]
  exact hs

/-- Squared radius in the first plane. -/
def fourRadius (s : Spin 4) : I :=
  ⟨‖coord 0 2 s‖^2, sq_nonneg _, (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (four_norm s)⟩

theorem continuous_fourRadius : Continuous fourRadius :=
  ((continuous_coord (N := 4) 0 2).norm.pow 2).subtype_mk (fun s => (fourRadius s).property)

def fourPrior : Measure I := (sphereLaw 4).map fourRadius

instance : IsProbabilityMeasure fourPrior :=
  ⟨by rw [fourPrior, Measure.map_apply continuous_fourRadius.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

def fourSample (a : I × Circle × Circle) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (Real.sqrt a.1.val • ((a.2.1 : ℂ).re, (a.2.1 : ℂ).im),
    Real.sqrt (1 - a.1.val) • ((a.2.2 : ℂ).re, (a.2.2 : ℂ).im))

theorem continuous_fourSample : Continuous fourSample := by
  have hc : Continuous (fun z : Circle => ((z : ℂ).re, (z : ℂ).im)) :=
    XY.continuous_re.prodMk XY.continuous_im
  have hu : Continuous (fun a : I × Circle × Circle => a.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  exact (hu.sqrt.smul (hc.comp (continuous_fst.comp continuous_snd))).prodMk
    ((continuous_const.sub hu).sqrt.smul (hc.comp (continuous_snd.comp continuous_snd)))

private def pair (w : ℂ) := (w.re, w.im)

private def fourOrbit (s : Spin 4) (z : Circle × Circle) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (pair (coord 0 2 s * (z.1 : ℂ)), pair (coord 1 3 s * (z.2 : ℂ)))

private theorem continuous_fourOrbit : Continuous (Function.uncurry fourOrbit) := by
  have hc : Continuous pair := Complex.continuous_re.prodMk Complex.continuous_im
  have hz : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtypeVal
  exact (hc.comp (((continuous_coord 0 2).comp continuous_fst).mul
    (hz.comp (continuous_fst.comp continuous_snd)))).prodMk
    (hc.comp (((continuous_coord 1 3).comp continuous_fst).mul
      (hz.comp (continuous_snd.comp continuous_snd))))

private def turn {i j : Fin (4 : ℕ+)} (h : i ≠ j) (z : Circle) : Spin 4 ≃ₜ Spin 4 :=
  rotateSpin (planeRotation h (-(z : ℂ).arg))

private theorem turn_coord {i j : Fin (4 : ℕ+)} (h : i ≠ j) (z : Circle) (s : Spin 4) :
    coord i j (turn h z s) = coord i j s * (z : ℂ) := by
  rw [turn, coord_rotation, neg_neg, ← Circle.coe_exp, Circle.exp_arg, mul_comm]

private theorem turn_other {i j k l : Fin (4 : ℕ+)} (h : i ≠ j) (z : Circle) (s : Spin 4)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    coord k l (turn h z s) = coord k l s := by
  have he (a : Fin (4 : ℕ+)) (hai : a ≠ i) (haj : a ≠ j) :
      (turn h z s).val a = s.val a := planeRotation_other h _ s.val hai haj
  rw [coord, he k hki hkj, he l hli hlj]
  rfl

private theorem fourOrbit_spin (z : Circle × Circle) :
    (sphereLaw 4).map (fun s => fourOrbit s z) = (sphereLaw 4).map fourCoord := by
  let h₀ : (0 : Fin (4 : ℕ+)) ≠ 2 := by decide
  let h₁ : (1 : Fin (4 : ℕ+)) ≠ 3 := by decide
  let T := turn h₀ z.1 ∘ turn h₁ z.2
  have ht : MeasurePreserving T (sphereLaw 4) (sphereLaw 4) :=
    (rotateSpin_measurePreserving _).comp (rotateSpin_measurePreserving _)
  have he : (fun s => fourOrbit s z) = fourCoord ∘ T := by
    funext s
    have hc (v : Spin 4) : fourCoord v = (pair (coord 0 2 v), pair (coord 1 3 v)) := by
      simp [fourCoord, pair, coord]
    dsimp only [Function.comp_apply, T]
    rw [hc, turn_coord,
      turn_other h₁ _ _ (by decide) (by decide) (by decide) (by decide),
      turn_other h₀ _ _ (by decide) (by decide) (by decide) (by decide), turn_coord]
    rfl
  rw [he, ← Measure.map_map continuous_fourCoord.measurable ht.measurable, ht.map_eq]

private theorem fourOrbit_angles (s : Spin 4) :
    (XY.uniform.prod XY.uniform).map (fourOrbit s) =
      (XY.uniform.prod XY.uniform).map (fun z => fourSample (fourRadius s, z)) := by
  obtain ⟨u, hu⟩ := XY.exists_align (coord 0 2 s)
  obtain ⟨v, hv⟩ := XY.exists_align (coord 1 3 s)
  let T := Prod.map (u * ·) (v * ·)
  have ht : MeasurePreserving T (XY.uniform.prod XY.uniform) (XY.uniform.prod XY.uniform) :=
    (measurePreserving_mul_left XY.uniform u).prod (measurePreserving_mul_left XY.uniform v)
  have he : (fun z => fourSample (fourRadius s, z)) = fourOrbit s ∘ T := by
    have h₁ : Real.sqrt (fourRadius s).val = ‖coord 0 2 s‖ := Real.sqrt_sq (norm_nonneg _)
    have hs : 1 - (fourRadius s).val = ‖coord 1 3 s‖^2 :=
      sub_eq_iff_eq_add'.mpr (four_norm s).symm
    funext z
    simp only [fourSample, h₁, hs, Real.sqrt_sq (norm_nonneg _), Function.comp_apply,
      fourOrbit, T, Prod.map, Circle.coe_mul, ← mul_assoc, hu, hv, pair, Prod.smul_mk,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have hm : Measurable (fourOrbit s) :=
    continuous_fourOrbit.measurable.comp measurable_prodMk_left
  rw [he, ← Measure.map_map hm ht.measurable, ht.map_eq]

/-- Conditional on the squared radius, both angles have independent Haar laws. -/
theorem four_split :
    (sphereLaw 4).map fourCoord =
      (fourPrior.prod (XY.uniform.prod XY.uniform)).map (fun a =>
        (Real.sqrt a.1.val • ((a.2.1 : ℂ).re, (a.2.1 : ℂ).im),
          Real.sqrt (1 - a.1.val) • ((a.2.2 : ℂ).re, (a.2.2 : ℂ).im))) := by
  let m := XY.uniform.prod XY.uniform
  change (sphereLaw 4).map fourCoord = (fourPrior.prod m).map fourSample
  have hr : MeasurePreserving fourRadius (sphereLaw 4) fourPrior :=
    ⟨continuous_fourRadius.measurable, rfl⟩
  have hp := hr.prod (MeasurePreserving.id m)
  have ho := continuous_fourOrbit.measurable
  have hf := continuous_fourSample.measurable
  rw [← hp.map_eq, Measure.map_map hf hp.measurable]
  trans ((sphereLaw 4).prod m).map (Function.uncurry fourOrbit)
  · ext S hS
    rw [Measure.map_apply ho hS, Measure.prod_apply_symm (ho hS)]
    symm
    trans ∫⁻ _ : Circle × Circle, ((sphereLaw 4).map fourCoord) S ∂m
    · refine lintegral_congr fun z => ?_
      have hz : Measurable (fun s => fourOrbit s z) := ho.comp measurable_prodMk_right
      change sphereLaw 4 ((fun s => fourOrbit s z) ⁻¹' S) = _
      rw [← Measure.map_apply hz hS, fourOrbit_spin]
    · simp
  · ext S hS
    rw [Measure.map_apply ho hS, Measure.map_apply (hf.comp hp.measurable) hS,
      Measure.prod_apply (ho hS), Measure.prod_apply ((hf.comp hp.measurable) hS)]
    refine lintegral_congr fun s => ?_
    have hs : Measurable (fourOrbit s) := ho.comp measurable_prodMk_left
    have ht : Measurable (fun z => fourSample (fourRadius s, z)) :=
      hf.comp measurable_prodMk_left
    change m (fourOrbit s ⁻¹' S) = m ((fun z => fourSample (fourRadius s, z)) ⁻¹' S)
    rw [← Measure.map_apply hs hS, ← Measure.map_apply ht hS]
    exact congrArg (fun ρ => ρ S) (fourOrbit_angles s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
