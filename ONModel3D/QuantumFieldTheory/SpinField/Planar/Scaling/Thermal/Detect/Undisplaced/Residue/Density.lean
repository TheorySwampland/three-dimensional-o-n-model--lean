module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Densities of a pilot law and of its Gaussian readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.White

open Scaling Scaling.Equator Scaling.Equator.Window
open Scaling.Equator.Window.Ramp Scaling.Equator.Window.Ramp.White

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable {ν : Channel.State} {U J : Finset Site} {D : Finset Tag} {X : ℝ}

private theorem empty_factor {g : Sample → ℝ≥0∞} (hg : Measurable g) (hu : On U ∅ g) :
    ∃ f : Pattern 2 U → ℝ≥0∞, Measurable f ∧ g = fun p => f (LayerBridge.Exterior.read U p.1) := by
  obtain ⟨σ, _⟩ := (ae_of_all spins (fun _ => True.intro)).exists
  let s := fun η : Pattern 2 U => (fillRegion U σ η, (0 : Tag → Channel.Vector))
  refine ⟨g ∘ s, hg.comp ((continuous_fill U σ).measurable.prodMk measurable_const), ?_⟩
  funext p
  apply hu
  · intro i hi
    simp [s, fillRegion, hi, LayerBridge.Exterior.read]
  · simp

private theorem empty_window (hν : ResamplesWindow β U ν)
    {g : Sample → ℝ≥0∞} (hg : Measurable g) (hu : On U ∅ g) :
    (∫⁻ p, g p ∂White.law ν X) =
      ∫⁻ p, g p * ENNReal.ofReal (weight β ν X U ∅ p) ∂base := by
  obtain ⟨f, hf, rfl⟩ := empty_factor hg hu
  have hm : Measurable (fun σ : Channel.Field => f (LayerBridge.Exterior.read U σ)) :=
    hf.comp (LayerBridge.Exterior.continuous_read U).measurable
  have he : ν.toMeasure.map (LayerBridge.Exterior.read U) =
      (reference 2 U).withDensity (fun η => ENNReal.ofReal (windowDensity 2 U (β, ν) η)) :=
    marginal_eq_withDensity hν
  have hd := (windowDensity 2 U (β, ν)).continuous.measurable.ennreal_ofReal
  have hq : Measurable fun η => f η * ENNReal.ofReal (windowDensity 2 U (β, ν) η) :=
    hf.mul hd
  simp only [weight, sum_empty, Real.exp_zero, mul_one, Budget.actual]
  rw [(spin_law X ν).lintegral_comp hm, ← lintegral_map hf (LayerBridge.Exterior.continuous_read U).measurable,
    he, lintegral_withDensity_eq_lintegral_mul _ hd hf, (base_read U).lintegral_comp hq]
  exact lintegral_congr fun _ => mul_comm _ _

private theorem at_insert (j : Tag) (hj : j ∉ D) (p : Sample) (z : Channel.Vector) :
    weight β ν X U (insert j D) (replace j (p, z)) =
      weight β ν X U D p * Real.exp (entry X j (replace j (p, z))) := by
  have hs : ∑ k ∈ D, entry X k (replace j (p, z)) = ∑ k ∈ D, entry X k p := by
    apply sum_congr rfl
    intro k hk
    exact entry_on rfl (Function.update_of_ne (ne_of_mem_of_not_mem hk hj) _ _)
  rw [weight, weight, sum_insert hj, hs, Real.exp_add]
  change Budget.actual β ν U p.1 * _ = _
  ring

private def insertWeight (X : ℝ) (j : Tag) (g : Sample → ℝ≥0∞)
    (v : Sample × Channel.Vector) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (entry X j (replace j v))) * g (replace j v)

private theorem measurable_add (X : ℝ) (j : Tag) {g : Sample → ℝ≥0∞} (hg : Measurable g) :
    Measurable (insertWeight X j g) := by
  have hm := (noise_fresh spins j).measurable
  exact ((measurable_entry X j).comp hm).exp.ennreal_ofReal.mul (hg.comp hm)

theorem full (X : ℝ) (hν : ResamplesWindow β U ν)
    (hd : ∀ j ∈ D, j.1 ∈ U)
    {g : Sample → ℝ≥0∞} (hg : Measurable g) (hu : On U D g) :
    (∫⁻ p, g p ∂White.law ν X) =
      ∫⁻ p, g p * ENNReal.ofReal (weight β ν X U D p) ∂base := by
  induction D using Finset.induction_on generalizing g with
  | empty => exact empty_window hν hg hu
  | @insert j D hj ih =>
    let a (p : Sample) := ∫⁻ z, insertWeight X j g (p, z) ∂Heat.noise (Fin 2)
    have ha : Measurable a :=
      (measurable_add X j hg).lintegral_prod_right' (ν := Heat.noise (Fin 2))
    have hb : On U D a := by
      intro x y ht hn
      refine lintegral_congr fun z => ?_
      have hm (k : Tag) (hk : k ∈ insert j D) :
          (replace j (x,z)).2 k = (replace j (y,z)).2 k := by
        by_cases he : k = j
        · subst k
          simp [replace]
        · simp [replace, he, hn k ((mem_insert.mp hk).resolve_left he)]
      unfold insertWeight
      rw [hu (replace j (x,z)) (replace j (y,z)) ht hm, entry_on (j := j) (x := replace j (x,z)) (y := replace j (y,z))
        (ht _ (hd j (mem_insert_self _ _))) (hm _ (mem_insert_self _ _))]
    have hm : Measurable (fun p : Sample => g p * ENNReal.ofReal (weight β ν X U (insert j D) p)) :=
      hg.mul (measurable_weight _ _ _ _).ennreal_ofReal
    have hr := (noise_fresh spins j)
    have hk : Measurable fun p => g (replace j p) *
        ENNReal.ofReal (weight β ν X U (insert j D) (replace j p)) := hm.comp hr.measurable
    refine (tilt_entry ν X j g hg).trans ((ih (fun k hk => hd k (mem_insert_of_mem hk))
      ha hb).trans ?_)
    rw [← hr.lintegral_comp hm, lintegral_prod _ hk.aemeasurable]
    apply lintegral_congr
    intro p
    unfold a
    have ha' : Measurable (fun z => insertWeight X j g (p,z)) :=
      (measurable_add X j hg).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_mul_const _ ha']
    refine lintegral_congr fun z => ?_
    rw [at_insert j hj, ENNReal.ofReal_mul (weight_pos _ _ _ _ _).le]
    unfold insertWeight
    ac_rfl

theorem observed (X : ℝ) (hν : ResamplesWindow β U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On J D f) :
    (∫⁻ p, f p ∂White.law ν X) = ∫⁻ p, f p * ENNReal.ofReal (density β ν X U J D p) ∂base := by
  have hA : On U D f := fun x y he hm => hu x y (fun i hi => he i (hJ hi)) hm
  let g := fun p => f p * ENNReal.ofReal (weight β ν X U D p)
  have hg : Measurable g := hf.mul (measurable_weight _ _ _ _).ennreal_ofReal
  have hm := refresh_fill (U \ J)
  have hi : Measurable fun p => g (fill (U \ J) p) := hg.comp hm.measurable
  apply (full X hν hD hf hA).trans
  change (∫⁻ p, g p ∂base) = _
  rw [← hm.lintegral_comp hg, lintegral_prod _ hi.aemeasurable]
  apply lintegral_congr
  intro p
  have he (η : Pattern 2 (U \ J)) : f (fill (U \ J) (p, η)) = f p := by
    apply hu
    · intro i hii
      simp [fill, fillRegion, hii]
    · exact fun _ _ => rfl
  have hk : Measurable fun η =>
      ENNReal.ofReal (weight β ν X U D (fill (U \ J) (p, η))) :=
    ((measurable_weight _ _ _ _).comp
      ((measurable_fill _).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  simp only [g, he, density]
  rw [lintegral_const_mul _ hk, ofReal_integral_eq_lintegral_ofReal
    (fiber_integrable ν X U _ D p) (ae_of_all _ fun _ => (weight_pos _ _ _ _ _).le)]

theorem law_density (X : ℝ) (hν : ResamplesWindow β U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) :
    Dual.Density same base (White.law ν X) (labels J D)
      (fun p => Real.log (density β ν X U J D p)) where
  meas := (measurable_density _ _ _ _ _).log
  use := on_iff.mp (fun x y he hf => congrArg Real.log (density_on _ _ _ hD x y he hf))
  finite := log_integrable ν X U J D
  formula g hg hu := by
    have hu' := on_iff.mpr hu
    let l := fun p => ENNReal.ofReal (density β ν X U J D p)
    have hl : Measurable l := (measurable_density _ _ _ _ _).ennreal_ofReal
    have he : (White.law ν X).map g = (base.withDensity l).map g := by
      ext s hs
      let q := fun p => s.indicator (fun _ => (1 : ℝ≥0∞)) (g p)
      have hq : Measurable q := (measurable_const.indicator hs).comp hg
      have hd : On J D q := by
        intro x y hx hy
        dsimp [q]
        rw [hu' x y hx hy]
      have hm : ∀ μ : Measure Sample, (∫⁻ p, q p ∂μ) = μ.map g s := by
        intro μ
        rw [Measure.map_apply hg hs, ← lintegral_indicator_one (hg hs)]
        refine lintegral_congr fun x => ?_
        by_cases hx : g x ∈ s
        · have h₁ : x ∈ g ⁻¹' s := hx
          dsimp only [q]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem h₁]
          rfl
        · have h₁ : x ∉ g ⁻¹' s := hx
          dsimp only [q]
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem h₁]
      rw [← hm, ← hm, observed X hν hJ hD hq hd, lintegral_withDensity_eq_lintegral_mul _ hl hq]
      exact lintegral_congr fun _ => mul_comm _ _
    have hi (μ : Measure Sample) : (∫ p, g p ∂μ) = ∫ x, x ∂μ.map g := by
      exact (integral_map (μ := μ) (f := fun x : ℝ => x)
        hg.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [hi, he, ← hi, integral_withDensity_eq_integral_toReal_smul hl
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [l]
    rw [ENNReal.toReal_ofReal (density_pos _ _ _ _ _ _).le, smul_eq_mul,
      Real.exp_log (density_pos _ _ _ _ _ _), mul_comm]

theorem cost_eq (X : ℝ) (hν : ResamplesWindow β U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) :
    cost same base (White.law ν X) (labels J D) =
      ∫ p, Real.log (density β ν X U J D p) ∂White.law ν X :=
  (law_density X hν hJ hD).compute

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.White
end
