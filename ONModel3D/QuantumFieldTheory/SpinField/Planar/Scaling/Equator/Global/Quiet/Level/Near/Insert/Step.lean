module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Evolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel

/-! An integral equation across a fixed observation. The values
at the crossing agree by cancellation of inverse cocycles. No
differentiability is required there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert

open MeasureTheory Set
open Dyson (Valid Word)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s r : ℝ} {k : Word}

theorem before (hr : Valid r k) (hs : s ∈ Icc 0 r) : Valid s k :=
  ⟨⟨hs.1,hs.2.trans hr.radius.2⟩,hr.order,fun p hp =>
    ⟨hs.2.trans (hr.room p hp).1,(hr.room p hp).2⟩⟩

def Step (w : Word → H) (F : ℝ → Word → H) (r : ℝ) (k : Word) :=
  IntegrableOn (fun t => F t ((t,())::k)) (Ioo 0 r) ∧
    F r k = w k + ∫ t in Ioo 0 r, F t ((t,())::k)

variable {w v : Word → H} {F G : ℝ → Word → H}

omit [CompleteSpace H] in
private theorem split {f : ℝ → H} (hs : s ∈ Icc 0 r)
    (hu : IntegrableOn f (Ioo 0 s)) (hv : IntegrableOn f (Ioo s r)) :
    IntegrableOn f (Ioo 0 r) ∧
      (∫ t in Ioo 0 r, f t) = (∫ t in Ioo 0 s, f t) + ∫ t in Ioo s r, f t := by
  have ha := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr hu
  have hb := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2).mpr hv
  have h := hs.1.trans hs.2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le h).mp (ha.trans hb),?_⟩
  simpa only [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le hs.1,
    intervalIntegral.integral_of_le hs.2,integral_Ioc_eq_integral_Ioo] using
    (intervalIntegral.integral_add_adjacent_intervals ha hb).symm

theorem Step.cross (hs : s ∈ Icc 0 r) (ha : Step w F s k)
    (hb : Step v G s k) (hc : Step v G r k)
    (B : H →L[ℂ] H) (he : F s k = B (G s k)) (hr : F r k = B (G r k))
    (hg : ∀ t ∈ Ioo s r, F t ((t,())::k) = B (G t ((t,())::k))) : Step w F r k := by
  have hi := hc.1.mono_set (Ioo_subset_Ioo_left hs.1)
  have hj : IntegrableOn (fun t => F t ((t,())::k)) (Ioo s r) :=
    (B.integrable_comp hi).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hg t ht).symm)
  obtain ⟨hi',hu⟩ := split hs ha.1 hj
  have hv := (split hs hb.1 hi).2
  have hz : (∫ t in Ioo s r, F t ((t,())::k)) = B (∫ t in Ioo s r, G t ((t,())::k)) := by
    rw [← B.integral_comp_comm hi]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hg)
  refine ⟨hi',?_⟩
  rw [hu,← add_assoc,← ha.2,he,hz,← map_add,hr,hc.2,hv,← add_assoc,← hb.2]

theorem Step.integrate (hr : 0 ≤ r) {g g' : ℝ → H}
    (hd : ∀ t, HasDerivAt g (g' t) t) (hg : Continuous g') (h₀ : g 0 = w k) (he : g r = F r k)
    (ht : ∀ t ∈ Ioo 0 r, g' t = F t ((t,())::k)) : Step w F r k := by
  have hi : IntegrableOn g' (Ioo 0 r) := hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨hi.congr_fun ht measurableSet_Ioo,?_⟩
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hg.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_of_le hr,integral_Ioc_eq_integral_Ioo,he,h₀] at hv
  rw [← integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono ht),hv,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert
end
