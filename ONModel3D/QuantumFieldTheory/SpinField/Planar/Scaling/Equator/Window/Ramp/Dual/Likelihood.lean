module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Adding and removing one Gaussian reading. Under the actual
law the reference likelihood includes the corresponding true spin.
The upper estimate is also valid before this spin is revealed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (j : Tag)

theorem record_replace (p : Sample) (z : Channel.Vector) :
    record X (replace j (p, z)) = replace j (record X p, signal X j p.1 + z) := by
  refine Prod.ext rfl ?_
  funext k
  by_cases hk : k = j
  · subst k
    simp [record, replace]
  · simp [record, replace, hk]

/-- The conditional Gaussian change of measure on one entry of the
whole table, retaining every other entry. -/
theorem tilt_entry (f : Sample → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂law ν X) =
      ∫⁻ p, ∫⁻ z, ENNReal.ofReal (Real.exp (entry X j (replace j (p, z)))) *
        f (replace j (p, z)) ∂Heat.noise (Fin 2) ∂law ν X := by
  have hm := (noise_fresh ν.toMeasure j).measurable
  have hu : Measurable (fun p => f (record X p)) := hf.comp (measurable_record X)
  have hv : Measurable fun p : Sample × Channel.Vector =>
      ENNReal.ofReal (Real.exp (entry X j (replace j p))) * f (replace j p) :=
    ((measurable_entry X j).comp hm).exp.ennreal_ofReal.mul (hf.comp hm)
  have ha : Measurable (fun p => f (record X (replace j p))) := hu.comp hm
  have hb := (preserving ν X).prod (MeasurePreserving.id (Heat.noise (Fin 2)))
  have hc : Measurable fun p : Sample × Channel.Vector =>
      ENNReal.ofReal (Real.exp (entry X j (replace j (Prod.map (record X) id p)))) *
        f (replace j (Prod.map (record X) id p)) := hv.comp hb.measurable
  rw [← (preserving ν X).lintegral_comp hf, ← lintegral_prod _ hv.aemeasurable,
    ← (noise_fresh ν.toMeasure j).lintegral_comp hu,
    ← hb.lintegral_comp hv, lintegral_prod _ ha.aemeasurable, lintegral_prod _ hc.aemeasurable]
  refine lintegral_congr fun p => ?_
  have he := tilt (signal X j p.1) (fun z => f (replace j (record X p, z)))
    (hf.comp (hm.comp (measurable_const.prodMk measurable_id)))
  simp only [Prod.map_apply, id_eq, record_replace]
  simpa only [entry, replace, Function.update_self, record] using he

variable {j} {A : Finset Label}

theorem upper_increment (u : Test Sample) (hu : Uses same (insert (Sum.inr j) A) u.f)
    (hj : Sum.inr j ∉ A) :
    u.value base (law ν X) ≤ ((noiseReset j).averaged u).value base (law ν X) +
      ∫ p, entry X j p ∂law ν X := by
  let w := noiseReset j
  let v := w.averaged u
  let f := fun p => u.f p - v.f p - entry X j p
  have hf : Measurable f := (u.meas.sub v.meas).sub (measurable_entry X j)
  have hf' : Integrable f (law ν X) :=
    ((u.integrable _).sub (v.integrable _)).sub (score_integrable ν X j)
  have hx : (∫⁻ p, ENNReal.ofReal (Real.exp (f p)) ∂law ν X) =
      ENNReal.ofReal (Real.exp 0) := by
    rw [tilt_entry ν X j _ hf.exp.ennreal_ofReal]
    have hz (p : Sample) : (∫⁻ z, ENNReal.ofReal (Real.exp (entry X j (replace j (p, z)))) *
        ENNReal.ofReal (Real.exp (f (replace j (p, z)))) ∂Heat.noise (Fin 2)) = 1 := by
      have hw : ∀ z, v.f (replace j (p, z)) = v.f p :=
        w.unchanged (w.uses (u := u) hu) hj p
      have he (z : Channel.Vector) :
          ENNReal.ofReal (Real.exp (entry X j (replace j (p, z)))) *
          ENNReal.ofReal (Real.exp (f (replace j (p, z)))) =
          ENNReal.ofReal (Real.exp (u.f (replace j (p, z)) - v.f p)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp only [f, hw]
        ring_nf
      have hi : Integrable (fun z => Real.exp (u.f (replace j (p, z)))) (Heat.noise (Fin 2)) :=
        (u.pull (fun z => replace j (p, z)) ((noise_fresh ν.toMeasure j).measurable.comp
          (measurable_const.prodMk measurable_id))).int_exp _
      simp only [he, Real.exp_sub]
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const (Real.exp (v.f p)))
        (ae_of_all _ fun _ => div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), integral_div]
      have ha : Real.exp (v.f p) =
          ∫ z, Real.exp (u.f (replace j (p, z))) ∂Heat.noise (Fin 2) := w.exponential u p
      rw [← ha, div_self (Real.exp_ne_zero _), ENNReal.ofReal_one]
    simp only [hz, lintegral_const, measure_univ, mul_one, Real.exp_zero, ENNReal.ofReal_one]
  have h := Dual.jensen hf' (exp_of_lintegral hf hx).2
  have hg : Integrable (fun p => u.f p - v.f p) (law ν X) :=
    (u.integrable _).sub (v.integrable _)
  unfold f at h
  rw [integral_sub hg (score_integrable ν X j), integral_sub (u.integrable _) (v.integrable _)] at h
  change u.value base _ ≤ v.value base _ + _
  unfold Test.value
  have he : v.logMean base = u.logMean base := w.preserve u
  rw [he]
  linarith only [h]

theorem lower_increment (h : Bounded same base (law ν X))
    (he : Sum.inl j.1 ∈ A) (hj : Sum.inr j ∉ A) :
    cost same base (law ν X) A + (∫ p, entry X j p ∂law ν X) ≤
      cost same base (law ν X) (insert (Sum.inr j) A) := by
  apply (le_sub_iff_add_le).mp
  apply cost_le
  intro u hu
  let f := fun p => u.f p + entry X j p
  have hf : Measurable f := u.meas.add (measurable_entry X j)
  have hi : Integrable f (law ν X) := (u.integrable _).add (score_integrable ν X j)
  have hs : Uses same (insert (Sum.inr j) A) f := by
    intro x y hxy
    have h₁ : x.1 j.1 = y.1 j.1 := hxy _ (mem_insert_of_mem he)
    have h₂ : x.2 j = y.2 j := hxy _ (mem_insert_self _ _)
    simp only [f, (hu.mono (subset_insert _ _)) x y hxy, entry, signal,
      Channel.signal, h₁, h₂]
  have hm := (noise_fresh spins j).measurable
  have hx : (∫⁻ p, ENNReal.ofReal (Real.exp (f p)) ∂base) =
      ENNReal.ofReal (Real.exp (u.logMean base)) := by
    have hm' : Measurable (fun p => ENNReal.ofReal (Real.exp (f (replace j p)))) :=
      hf.exp.ennreal_ofReal.comp hm
    rw [← (noise_fresh spins j).lintegral_comp hf.exp.ennreal_ofReal,
      lintegral_prod _ hm'.aemeasurable, u.exp_mean,
      ofReal_integral_eq_lintegral_ofReal (u.int_exp base)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine lintegral_congr fun p => ?_
    have hw : ∀ z, u.f (replace j (p, z)) = u.f p := (noiseReset j).unchanged hu hj p
    have ha : (∫⁻ z, ENNReal.ofReal (Real.exp (score (signal X j p.1) z))
        ∂Heat.noise (Fin 2)) = 1 := by
      simpa using (tilt (signal X j p.1) (fun _ => 1) measurable_const).symm
    have ht (z : Channel.Vector) : entry X j (replace j (p, z)) = score (signal X j p.1) z :=
      by simp [entry, replace]
    have hk : Measurable fun z => ENNReal.ofReal (Real.exp (score (signal X j p.1) z)) := by
      have hs' : Measurable (score (signal X j p.1)) := by unfold score; fun_prop
      exact hs'.exp.ennreal_ofReal
    simp only [f, hw, ht, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul _ hk, ha, mul_one]
  obtain ⟨hfi, heq⟩ := exp_of_lintegral hf hx
  have hm := variational (h _) hf hs hi hfi ((Real.exp_pos _).trans_eq heq.symm)
  rw [heq, Real.log_exp] at hm
  unfold f at hm
  rw [integral_add (u.integrable _) (score_integrable ν X j)] at hm
  unfold Test.value
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
