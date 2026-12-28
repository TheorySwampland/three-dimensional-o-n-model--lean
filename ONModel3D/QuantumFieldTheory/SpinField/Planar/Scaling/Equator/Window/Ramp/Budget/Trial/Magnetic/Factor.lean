module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Independent
import Mathlib.Tactic.Linarith

/-! # Likelihood of a finite family of two-sign reports -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

theorem channel_bound (j : Tag) (p : Sample) :
    1 / 2 ≤ channel j p ∧ channel j p ≤ 3 / 2 := Relay.trial_bound ..

theorem channel_pos (j : Tag) (p : Sample) : 0 < channel j p :=
  lt_of_lt_of_le (by norm_num) (channel_bound j p).1

theorem measurable_channel (j : Tag) : Measurable (channel j) := by
  have hm := (measurable_pi_apply j).comp
    (measurable_snd : Measurable (Prod.snd : Sample → Tag → Relay.Bit))
  refine measurable_const.add (Finset.measurable_fun_sum _ fun i _ => ?_)
  refine ((measurable_of_finite (fun y => Relay.answer y i)).comp hm).mul ?_
  exact (((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2)).measurable.comp
    measurable_fst.fst)

theorem measurable_factor (A : Finset Tag) : Measurable (factor A) :=
  Finset.measurable_fun_prod _ fun j _ => measurable_channel j

theorem factor_pos (A : Finset Tag) (p : Sample) : 0 < factor A p :=
  Finset.prod_pos fun j _ => channel_pos j p

theorem factor_bounds (A : Finset Tag) (p : Sample) :
    (1 / 2 : ℝ) ^ A.card ≤ factor A p ∧ factor A p ≤ (3 / 2 : ℝ) ^ A.card := by
  simp only [factor,← prod_const]
  exact ⟨prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ => (channel_bound j p).1),
    prod_le_prod₀ (fun j _ => (channel_pos j p).le) (fun j _ => (channel_bound j p).2)⟩

theorem factor_on {U : Finset Site} {A : Finset Tag} (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {p q : Sample} (hs : ∀ i ∈ U, p.1.1 i = q.1.1 i) (hb : ∀ j ∈ A, p.2 j = q.2 j) :
    factor A p = factor A q := by
  refine prod_congr rfl fun j hj => ?_
  unfold channel Relay.trial
  rw [Relay.reading_congr (fun i hi => hs i (ha j hj hi)) j.2.2,hb j hj]

theorem channel_mass (j : Tag) (p : Sample) :
    (∫⁻ y, ENNReal.ofReal (channel j (replace j (p,y))) ∂fair) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_finite)
    (ae_of_all _ fun y => (channel_pos j (replace j (p,y))).le),integral_fair]
  simp only [channel,replace,Function.update_self,Relay.trial_mass,ENNReal.ofReal_one]

theorem factor_insert {A : Finset Tag} {j : Tag} (hj : j ∉ A) (p : Sample) (y : Relay.Bit) :
    factor (insert j A) (replace j (p,y)) = channel j (replace j (p,y)) * factor A p := by
  rw [factor,prod_insert hj]
  refine congrArg (_ * ·) (prod_congr rfl fun k hk => ?_)
  simp only [channel,replace,Function.update_of_ne (show k ≠ j from fun h => hj (h ▸ hk))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
