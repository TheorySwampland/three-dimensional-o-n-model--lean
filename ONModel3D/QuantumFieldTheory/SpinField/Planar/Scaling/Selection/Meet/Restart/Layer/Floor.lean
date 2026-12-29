module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Limit
import Mathlib.Tactic.Ring

/-! A single prescribed report controls the full norm of an
exterior test. This uses the actual uniform letter floor and never
a bound depending on the size of the approximation box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open LocalTest
open scoped Classical ENNReal Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} (hk : K.push q = q)
    {κ : ℝ} {S W : Finset Site} {i : Site}

omit [Fintype A] [Nonempty A] in
theorem outside_event (hi : i ∉ S) (y : ↥S → A) :
    ∃ B : Set (↥(↑({i} : Finset Site) : Set Site)ᶜ → A),
      MeasurableSet B ∧ Reference.outside {i} B = event S y := by
  let j : ↥S → ↥(↑({i} : Finset Site) : Set Site)ᶜ := fun v =>
    ⟨v.val,by
      intro h
      have hv : v.val = i := mem_singleton.mp h
      exact hi (hv ▸ v.property)⟩
  let g := fun x : ↥(↑({i} : Finset Site) : Set Site)ᶜ → A => x ∘ j
  have hm : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  exact ⟨g ⁻¹' {y},(measurableSet_singleton _).preimage hm,rfl⟩

omit [Fintype A] [Nonempty A] in
theorem floor_event (hκ : 0 ≤ κ) (h : Lower q κ) (hi : i ∉ S)
    (x : ↥({i} : Finset Site) → A) (y : ↥S → A) :
    κ * entries q S y ≤ q.toMeasure.real (event {i} x ∩ event S y) := by
  obtain ⟨B,hB,he⟩ := outside_event hi y
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) (h {i} x B hB)
  rw [card_singleton,pow_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal hκ,he] at ht
  exact ht

include hk in
theorem cut_square (S : Finset Site) (x : ↥({i} : Finset Site) → A)
    (a : (↥S → A) → ℝ) :
    ‖cut {i} x ((Hilbert.tests q).expand S a)‖^2 =
      ∑ y, q.toMeasure.real (event {i} x ∩ event S y) * a y^2 := by
  let f := (Hilbert.tests q).expand S a
  change ‖cut {i} x f‖^2 = _
  rw [← real_inner_self_eq_norm_sq,cut_inner,nested (Subset.refl _),
    ite_eq_left (show project (Subset.refl ({i} : Finset Site)) x = x from rfl)]
  have ht := (source hk).test_inner S a (cut {i} x f)
  refine ht.trans (sum_congr rfl fun y _ => ?_)
  have he : cut S y f = a y • (Hilbert.tests q).word S y := restrict_expand S y a
  rw [← inner_average hk,← cut_law hk,cut_commute,he]
  change a y * (source hk).law (LocalTest.restrict q {i} x
    (a y • (Hilbert.tests q).word S y)) = _
  rw [map_smul,map_smul,smul_eq_mul]
  change a y * (a y * (source hk).law (cut {i} x ((Hilbert.tests q).word S y))) = _
  rw [cut_law hk,inner_average hk,Sample.average_word,
    measureReal_restrict_apply (measurable_event _ _)]
  ring

include hk in
theorem cut_floor (hκ : 0 ≤ κ) (h : Lower q κ) (hi : i ∉ S)
    (x : ↥({i} : Finset Site) → A) (a : (↥S → A) → ℝ) :
    κ * ‖(Hilbert.tests q).expand S a‖^2 ≤ ‖cut {i} x ((Hilbert.tests q).expand S a)‖^2 := by
  have he : ‖(Hilbert.tests q).expand S a‖^2 =
      ∑ y, entries q S y * a y^2 := (source hk).norm_expand S a
  rw [he,mul_sum,cut_square hk]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (floor_event hκ h hi x y) (sq_nonneg _)

include hk in
theorem fixed_floor (hκ : 0 ≤ κ) (h : Lower q κ) (x : ↥({i} : Finset Site) → A)
    {f : Hilbert q} (hf : condition q i f = f) :
    κ * ‖f‖^2 ≤ ‖cut {i} x f‖^2 := by
  have ht := puncture_limit hk i f
  rw [hf] at ht
  have hm := ((LocalTest.restrict q {i} x).continuous.tendsto _).comp ht
  refine le_of_tendsto_of_tendsto' ((ht.norm.pow 2).const_mul κ) (hm.norm.pow 2)
    fun n => ?_
  simp only [Function.comp_apply,Sample.localize_apply,Sample.projection]
  exact cut_floor hk hκ h (notMem_erase i (cubes.box n)) x _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
