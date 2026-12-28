module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Gaussian
import Mathlib.MeasureTheory.Integral.Pi

/-! # Joint integrability of the white likelihood on the copies

For fixed spins the product of the Gaussian factors is positive.
Its integral is continuous in the spin copies, hence integrable on
the compact spin space for every prior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Finset Magnetic

theorem replica_weight (μ : Channel.State) (X : ℝ) (D : Finset White.Tag) (k : ℕ) :
    Integrable (fun p : (Fin k → Channel.Field) × Joint.Output =>
      ∏ i, Joint.gaussian X D p.2.1 (p.1 i))
        ((Measure.pi fun _ => μ.toMeasure).prod Joint.referenceLaw) := by
  have hm : Measurable (fun p : (Fin k → Channel.Field) × Joint.Output =>
      ∏ i, Joint.gaussian X D p.2.1 (p.1 i)) := by
    refine Finset.measurable_fun_prod _ fun i _ => Measurable.exp
      (Finset.measurable_fun_sum _ fun j _ => ?_)
    exact (White.measurable_entry X j).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd.fst)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun ω => (gaussian_integrable X D ω).comp_fst bits, ?_⟩
  have hc := (continuous_gaussian_moment X D k).integrable_of_hasCompactSupport
    (μ := Measure.pi fun _ : Fin k => μ.toMeasure) (.of_compactSpace _)
  refine hc.congr (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← gaussian_moment X D ω]
  have hp (p : Joint.Output) :
      0 ≤ ∏ i, Joint.gaussian X D p.1 (ω i) :=
    prod_nonneg fun _ _ => (Real.exp_pos _).le
  simp only [Real.norm_of_nonneg (hp _), Joint.referenceLaw]
  rw [integral_fun_fst (fun z => ∏ i, Joint.gaussian X D z (ω i)), probReal_univ, one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
