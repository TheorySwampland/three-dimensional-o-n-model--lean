module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Embed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Operator.Positive

/-! The two thermal resets of the density root are strictly positive
in conditional coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical

open Planar.Recovery.Plane.Arm.Product (Code)
open Critical Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Equator.Loop.Time.Light
open Equator.Loop.Time.Lower.Frame (twoSlots twoSlots_ae twoSlotsCoords twoSlotsCoords_preserving)
open Equator.Plane.Bridge (Config)
open Collar (Joint)
open Reset (table symm_congr)
open scoped ENNReal Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2} {V : Ultrafilter Index}
    {X Y : Set ℂ} {hd : Disjoint X Y} {β : ℕ → Length.Band} (I : Joint β ρ π G a U μ V hd)
    {R R' : Code → ℝ} (hRm : Measurable R) (hRm' : Measurable R')
    (hR : ∀ c, 0 < R c ∧ R c ≤ 1) (hR' : ∀ c, 0 < R' c ∧ R' c ≤ 1)

local notation "D" => table I.q hRm hRm' hR hR'
local notation "E" => twoSlots I.q D rfl rfl rfl

/-- The density root as a function of the three codes. -/
def flatRoot (z : Code × Code × Code) : ℝ := I.k (z.1, ![z.2.1, z.2.2])

theorem flatRoot_measurable : Measurable (flatRoot I) := I.measurable_k.comp twoSlotsCoords.symm.measurable

private theorem mass {i : Fin 2} {N : Set (Code × Code)} (hN : MeasurableSet N) :
    ∫⁻ z in (fun z : Code × (Fin 2 → Code) => (z.1, z.2 i)) ⁻¹' N, ENNReal.ofReal (I.k z ^ 2) ∂I.q.law =
      (I.q.base.compProd (I.q.slot i)) N := by
  have hm : Measurable fun z : Code × (Fin 2 → Code) => (z.1, z.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hs : Measurable (I.codes.slot i) := I.codes.ambient_c.prodMk (I.codes.ambient_x i)
  have hj : Measurable I.codes.joint := I.codes.ambient_c.prodMk (Measurable.of_eval fun i => I.codes.ambient_x i)
  rw [← withDensity_apply _ (hm hN), ← I.law, Measure.map_apply hj (hm hN)]
  exact ((congrArg (fun M => M N) (I.codes.chart_slot _ _ i)).trans (Measure.map_apply hs hN)).symm

private theorem flat_mass {S : Set (Code × Code × Code)} (hS : MeasurableSet S) :
    ∫⁻ z in S, ENNReal.ofReal (flatRoot I z ^ 2) ∂(D).law =
      ∫⁻ z in twoSlotsCoords ⁻¹' S, ENNReal.ofReal (I.k z ^ 2) ∂I.q.law := by
  have hp := twoSlotsCoords_preserving I.q D rfl rfl rfl
  have hm : Measurable fun z => ENNReal.ofReal (flatRoot I z ^ 2) :=
    ((flatRoot_measurable I).pow_const 2).ennreal_ofReal
  rw [← hp.setLIntegral_comp_preimage hS hm]
  refine lintegral_congr fun z => ?_
  change ENNReal.ofReal (I.k (twoSlotsCoords.symm (twoSlotsCoords z)) ^ 2) = _
  rw [MeasurableEquiv.symm_apply_apply]

private theorem flat_finite : ∫⁻ z, ENNReal.ofReal (flatRoot I z ^ 2) ∂(D).law ≠ ∞ := by
  have h := flat_mass I hRm hRm' hR hR' MeasurableSet.univ
  have h' := mass I (i := 0) MeasurableSet.univ
  rw [Measure.restrict_univ, Set.preimage_univ, Measure.restrict_univ] at h
  rw [Set.preimage_univ, Measure.restrict_univ] at h'
  rw [h, h']
  exact measure_ne_top _ _

/-- The root of the density in the conditional coordinates. -/
abbrev root : I.q.space := I.root_memLp.toLp _

theorem root_flat : ⇑((E).symm (root I)) =ᵐ[(D).law] fun z => ((flatRoot I z : ℝ) : ℂ) :=
  symm_congr I hRm hRm' hR hR' I.root_memLp.coeFn_toLp

theorem left_root {T : Lp ℂ 2 (D).law →L[ℂ] Lp ℂ 2 (D).law}
    (hT : ∀ (f : Lp ℂ 2 (D).law) (g : Code × Code × Code → ℂ), ⇑f =ᵐ[(D).law] g → ⇑(T f) =ᵐ[(D).law] (D).left g) :
    ∀ᵐ z ∂I.q.law, 0 < (E (T ((E).symm (root I))) z).re ∧ (E (T ((E).symm (root I))) z).im = 0 := by
  have h := (D).left_pos (flatRoot_measurable I) (fun _ => I.nonneg _) (flat_finite I hRm hRm' hR hR')
    fun N hN => (flat_mass I hRm hRm' hR hR' ((D).base_left.measurable hN)).trans (mass I (i := 1) hN)
  have hp := (twoSlotsCoords_preserving I.q D rfl rfl rfl).quasiMeasurePreserving
  filter_upwards [twoSlots_ae I.q D rfl rfl rfl (T ((E).symm (root I))),
    hp.ae (hT _ _ (root_flat I hRm hRm' hR hR')), hp.ae h] with z h₁ h₂ h₃
  rw [h₁, show T ((E).symm (root I)) (z.1, z.2 0, z.2 1) = _ from h₂]
  exact h₃

theorem right_root {T : Lp ℂ 2 (D).law →L[ℂ] Lp ℂ 2 (D).law}
    (hT : ∀ (f : Lp ℂ 2 (D).law) (g : Code × Code × Code → ℂ), ⇑f =ᵐ[(D).law] g → ⇑(T f) =ᵐ[(D).law] (D).right g) :
    ∀ᵐ z ∂I.q.law, 0 < (E (T ((E).symm (root I))) z).re ∧ (E (T ((E).symm (root I))) z).im = 0 := by
  have h := (D).right_pos (flatRoot_measurable I) (fun _ => I.nonneg _) (flat_finite I hRm hRm' hR hR')
    fun N hN => (flat_mass I hRm hRm' hR hR' ((D).base_right.measurable hN)).trans (mass I (i := 0) hN)
  have hp := (twoSlotsCoords_preserving I.q D rfl rfl rfl).quasiMeasurePreserving
  filter_upwards [twoSlots_ae I.q D rfl rfl rfl (T ((E).symm (root I))),
    hp.ae (hT _ _ (root_flat I hRm hRm' hR hR')), hp.ae h] with z h₁ h₂ h₃
  rw [h₁, show T ((E).symm (root I)) (z.1, z.2 0, z.2 1) = _ from h₂]
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical
end
