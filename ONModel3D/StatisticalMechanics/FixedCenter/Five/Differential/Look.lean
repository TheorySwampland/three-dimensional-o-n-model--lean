module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Slice
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Line
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Integral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Resampling a conditional share under the normalized split law, for
arbitrary integrable tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Function Set Slope
open Split (Weight Box law)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
local notation "E" => (ι → ℝ)
local notation "U" => Icc (0 : ℝ) 1

variable {p f : (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
theorem integrable_weight_iff (hd : Box d) (hp : Weight d p) :
    Integrable f (law d p) ↔ IntegrableOn (fun w => p w * f w) (Icc 0 d) := by
  rw [integrable_density_iff (hp.hasDensity hd)]
  let Z := (∏ i, d i) * Split.mass d p
  have hZ : 0 < Z := hp.normalizer hd
  constructor
  · intro h
    refine (Integrable.const_mul h Z).congr (ae_of_all _ fun w => ?_)
    change Z * (p w / Z * f w) = p w * f w
    field_simp
  · intro h
    refine (Integrable.div_const h Z).congr (ae_of_all _ fun w => ?_)
    change p w * f w / Z = p w / Z * f w
    ring

omit [DecidableEq ι] in
theorem integral_weight (hd : Box d) (hp : Weight d p) (f : E → ℝ) :
    (∫ x, f x ∂law d p) = (∫ x in Icc 0 d, p x * f x) / ((∏ i, d i) * Split.mass d p) := by
  rw [Heat.integral_eq_density measurableSet_Icc (hp.hasDensity hd), ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => div_mul_eq_mul_div _ _ _)

omit [Fintype ι] in
theorem look_eq (d : E) (p : E → ℝ) (i : ι) (f : E → ℝ) (w : E) :
    look d p w i f = (∫ t in U, p (line d w i t) * f (line d w i t)) / normal d p w i := by
  rw [look, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  unfold density
  ring

omit [Fintype ι] in
theorem look_line (d : E) (p : E → ℝ) (i : ι) (f : E → ℝ) (w : E) (t : ℝ) :
    look d p (line d w i t) i f = look d p w i f := by
  simp only [look, density, normal, line, update_idem]

theorem integrable_look (hd : Box d) (hp : Weight d p) (i : ι) (hf : Integrable f (law d p)) :
    Integrable (fun w => look d p w i f) (law d p) := by
  have h := preserving_line hd.pos i
  have hi := (integrable_weight_iff hd hp).mp hf
  have hn : IntegrableOn (fun w => normal d p w i) (Icc 0 d) :=
    (h.integrable_comp_of_integrable (hp.cont.continuousOn.integrableOn_compact
      (μ := volume) isCompact_Icc)).integral_prod_left
  have h1 : IntegrableOn (fun w => ∫ t in U, p (line d w i t) * f (line d w i t)) (Icc 0 d) :=
    (h.integrable_comp_of_integrable hi).integral_prod_left
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0 : E) ≤ d from fun j => (hd.pos j).le)) hp.cont.continuousOn
  have hz0 := hp.pos _ hz
  have h2 (w : E) (hw : w ∈ Icc 0 d) : p z ≤ normal d p w i := by
    rw [← integral_unit_const (p z)]
    exact integral_unit_mono continuousOn_const
      (hp.cont.comp (line_cont d w i)).continuousOn fun t ht => hmin (line_mem hd hw i ht)
  have h3 : IntegrableOn (fun w => look d p w i f) (Icc 0 d) := by
    simp only [look_eq]
    refine (h1.norm.div_const (p z)).mono'
      ((h1.aemeasurable.div hn.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
    rw [norm_div, Real.norm_eq_abs (normal _ _ _ _), abs_of_pos (normal_pos hd hp hw i)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hz0 (h2 w hw)
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp.cont.continuousOn (s := Icc 0 d))
  exact (integrable_weight_iff hd hp).mpr
    (Integrable.bdd_mul h3 hp.cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun w hw => hP w hw))

/-- Averaging a conditional expectation gives the original integral. -/
theorem integral_look (hd : Box d) (hp : Weight d p) (i : ι) (hf : Integrable f (law d p)) :
    (∫ w, look d p w i f ∂law d p) = ∫ w, f w ∂law d p := by
  have hi := (integrable_weight_iff hd hp).mp hf
  have hj := (integrable_weight_iff hd hp).mp (integrable_look hd hp i hf)
  rw [integral_weight hd hp, integral_weight hd hp, integral_line hd.pos i hj,
    integral_line hd.pos i hi]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
  simp only [look_line]
  rw [integral_mul_const, look_eq]
  exact mul_div_cancel₀ _ (normal_pos hd hp hw i).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
