module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Localization
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The coordinate projections in the predictor space are the actual
conditional expectations. Every atom has positive mass, so there is
even a pointwise identification of the two table entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal

open Reference Reading Reading.Orbit MeasureTheory Filter Finset
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S : Finset Site}

theorem evaluate_word (q : Letters A) (S : Finset Site) (a : (↥S → A) → ℝ) :
    ⇑((Hilbert.tests q).expand S a) =ᵐ[q.toMeasure] a ∘ S.restrict := by
  have he (x : ↥S → A) : ⇑(a x • (Hilbert.tests q).word S x) =ᵐ[q.toMeasure]
      fun z => a x * (event S x).indicator (fun _ => (1:ℝ)) z := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _
      (measurable_event S x) (measure_ne_top _ _) (1:ℝ)] with z hz
    exact congrArg (a x * ·) hz
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hh := ae_all_iff.mpr he
  filter_upwards [hh] with z hz
  simp_rw [hz]
  rw [sum_eq_single_of_mem (S.restrict z) (mem_univ _) ?_]
  · rw [Set.indicator_of_mem (by exact rfl),mul_one,Function.comp_apply]
  intro y _ hy
  rw [Set.indicator_of_notMem (show z ∉ event S y from fun h => hy (Eq.symm h)),mul_zero]

variable [Nonempty A] {b : ℕ} {K : Channel b A} (hk : K.push q = q)

theorem integral_average (x : ↥S → A) (f : Hilbert q) :
    (∫ z in event S x, f z ∂q.toMeasure) = entries q S x * (source hk).average S x f := by
  rw [(source hk).weighted_average]
  exact (L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _) f).symm

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem restrict_le (S : Finset Site) :
    MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance ≤
      (inferInstance : MeasurableSpace (Site → A)) :=
  (Finset.measurable_restrict _).comap_le

theorem on_atom (S : Finset Site) (f : Hilbert q) (x : Site → A) :
    (q.toMeasure[f | MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance]) x =
      (source hk).average S (S.restrict x) f := by
  let g := q.toMeasure[f |
    MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance]
  have hm := restrict_le (A := A) S
  have hs : MeasurableSet[MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance]
      (event S (S.restrict x)) :=
    ⟨_,measurableSet_singleton (S.restrict x),rfl⟩
  have hg : Measurable[MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance] g :=
    stronglyMeasurable_condExp.measurable
  have he : ∀ z ∈ event S (S.restrict x), g z = g x := fun _ hz => hg.factorsThrough hz
  have hf : Integrable (⇑f) q.toMeasure := (Lp.memLp f).integrable (by norm_num)
  have ht := setIntegral_condExp hm hf hs
  rw [integral_average hk,setIntegral_congr_fun (g := fun _ => g x)
    (hm _ hs) he,setIntegral_const,smul_eq_mul] at ht
  exact mul_left_cancel₀ ((source hk).positive _ _).ne' ht

theorem localize_ae (S : Finset Site) (f : Hilbert q) :
    ⇑((source hk).localize S f) =ᵐ[q.toMeasure]
      q.toMeasure[f | MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance] := by
  rw [Sample.localize_apply,Sample.projection]
  exact (evaluate_word q S _).trans (.of_forall fun x => (on_atom hk S f x).symm)

theorem residual_square (S : Finset Site) (f : Hilbert q) :
    ‖f - (source hk).localize S f‖^2 =
      ∫ z, |f z - (q.toMeasure[f |
        MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance]) z| ^ 2 ∂q.toMeasure := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f ((source hk).localize S f),localize_ae hk S f] with z hz h
  rw [hz,Pi.sub_apply,h,real_inner_self_eq_norm_sq,Real.norm_eq_abs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal
