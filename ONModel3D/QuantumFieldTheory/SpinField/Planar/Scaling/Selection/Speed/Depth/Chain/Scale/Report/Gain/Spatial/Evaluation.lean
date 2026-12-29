module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Adjoint
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The conditional expectation of a realized report, under its own letter law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial

open Reference Meet.Reading MeasureTheory Filter
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A}

theorem on_atom (hq : ∀ S x, 0 < entries q S x) (S : Finset Site) (f : Hilbert q)
    (x : Site → A) :
    (q.toMeasure[f | MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance]) x =
      (Hilbert.sample q hq).average S (S.restrict x) f := by
  let g := q.toMeasure[f |
    MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance]
  have hm := Meet.Terminal.restrict_le (A := A) S
  have hs : MeasurableSet[MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance]
      (event S (S.restrict x)) :=
    ⟨_, measurableSet_singleton (S.restrict x), rfl⟩
  have hg : Measurable[MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance] g :=
    stronglyMeasurable_condExp.measurable
  have he : ∀ z ∈ event S (S.restrict x), g z = g x := fun _ hz => hg.factorsThrough hz
  have hf : Integrable (⇑f) q.toMeasure := (Lp.memLp f).integrable (by norm_num)
  have ht := setIntegral_condExp hm hf hs
  rw [integral_average hq, setIntegral_congr_fun (g := fun _ => g x)
    (hm _ hs) he, setIntegral_const, smul_eq_mul] at ht
  exact mul_left_cancel₀ (hq _ _).ne' ht

theorem localize_ae (hq : ∀ S x, 0 < entries q S x) (S : Finset Site) (f : Hilbert q) :
    ⇑((Hilbert.sample q hq).localize S f) =ᵐ[q.toMeasure]
      q.toMeasure[f | MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance] := by
  rw [Sample.localize_apply, Sample.projection]
  exact (Meet.Terminal.evaluate_word q S _).trans (.of_forall fun x => (on_atom hq S f x).symm)

theorem residual_square (hq : ∀ S x, 0 < entries q S x) (S : Finset Site) (f : Hilbert q) :
    ‖f - (Hilbert.sample q hq).localize S f‖ ^ 2 =
      ∫ z, |f z - (q.toMeasure[f |
        MeasurableSpace.comap (S.restrict (π := fun _ => A)) inferInstance]) z| ^ 2 ∂q.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f ((Hilbert.sample q hq).localize S f), localize_ae hq S f] with z hz h
  rw [hz, Pi.sub_apply, h, real_inner_self_eq_norm_sq, Real.norm_eq_abs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial
end
