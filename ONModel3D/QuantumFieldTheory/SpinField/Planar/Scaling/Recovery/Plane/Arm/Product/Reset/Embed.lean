module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Annulus.Chart
import Mathlib.Tactic.Ring

/-! In the conditional coordinates of two holes the weighted resets are the
two resets of a table of strictly positive factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical Scaling Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Lower.Frame (twoSlots twoSlots_symm_ae twoSlotsCoords twoSlotsCoords_preserving)
open Scaling.Equator.Plane.Bridge (Config)
open Hole (Reading)
open Collar (Reads Codes Word Joint pairVector pairFun pairFun_memLp)
open scoped Topology

/-- The two strictly positive factors over the conditional laws of a chart. -/
def table (q : Chart (Fin 2) Code Code) {R R' : Code → ℝ} (hRm : Measurable R) (hRm' : Measurable R')
    (hR : ∀ c, 0 < R c ∧ R c ≤ 1) (hR' : ∀ c, 0 < R' c ∧ R' c ≤ 1) : Table Code Code Code where
  ρ := q.base
  μ := q.slot 0
  ν := q.slot 1
  prob := q.prob
  markov_left := q.markov 0
  markov_right := q.markov 1
  r _ c := R c
  s _ c := R' c
  measurable_r := hRm.comp measurable_snd
  measurable_s := hRm'.comp measurable_snd
  r_pos _ c := (hR c).1
  s_pos _ c := (hR' c).1
  r_le _ c := (hR c).2
  s_le _ c := (hR' c).2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2} {V : Ultrafilter Index}
    {X Y : Set ℂ} {hd : Disjoint X Y} (J : Joint ρ π G a U μ V hd)
    {R R' : Code → ℝ} (hRm : Measurable R) (hRm' : Measurable R')
    (hR : ∀ c, 0 < R c ∧ R c ≤ 1) (hR' : ∀ c, 0 < R' c ∧ R' c ≤ 1)

local notation "D" => table J.q hRm hRm' hR hR'
local notation "E" => twoSlots J.q D rfl rfl rfl

/-- The square-integrable function of a word. -/
abbrev wordValue (w : Word ρ π G a U J.codes) : J.q.space :=
  w.value _ (measurableSet_lt measurable_const J.measurable_k)

/-- The function of a word on the table of the three codes. -/
def flat (F H : Code × Code → ℝ) (z : Code × Code × Code) : ℂ :=
  ((F (z.1, z.2.1) * H (z.1, z.2.2) : ℝ) : ℂ)

theorem symm_congr {f : J.q.space} {g : Code × (Fin 2 → Code) → ℂ} (h : ⇑f =ᵐ[J.q.law] g) :
    ⇑((E).symm f) =ᵐ[(D).law] fun z => g (z.1, ![z.2.1, z.2.2]) :=
  (twoSlots_symm_ae J.q D rfl rfl rfl f).trans
    ((MeasurePreserving.symm twoSlotsCoords
      (twoSlotsCoords_preserving J.q D rfl rfl rfl)).quasiMeasurePreserving.ae_eq_comp h)

theorem word_flat (w : Word ρ π G a U J.codes) :
    ⇑((E).symm (wordValue J w)) =ᵐ[(D).law] flat w.F w.H :=
  symm_congr J hRm hRm' hR hR'
    (pairFun_memLp _ w.measurable_F w.measurable_H w.F_le w.H_le).coeFn_toLp

theorem left_flat (F H : Code × Code → ℝ) (z : Code × Code × Code) :
    (D).left (flat F H) z = flat (slotReset J.codes 0 R F) H z := by
  have h (b : Code) : ((R b : ℝ) : ℂ) * flat F H (z.1, b, z.2.2) =
      ((R b * F (z.1, b) * H (z.1, z.2.2) : ℝ) : ℂ) := by
    rw [flat, ← Complex.ofReal_mul, mul_assoc]
  change ((R z.2.1 : ℝ) : ℂ) * ∫ b, ((R b : ℝ) : ℂ) * flat F H (z.1, b, z.2.2) ∂J.q.slot 0 z.1 = _
  simp only [h]
  rw [integral_complex_ofReal, integral_mul_const, ← Complex.ofReal_mul, flat, slotReset, mul_assoc]
  rfl

theorem right_flat (F H : Code × Code → ℝ) (z : Code × Code × Code) :
    (D).right (flat F H) z = flat F (slotReset J.codes 1 R' H) z := by
  have h (b : Code) : ((R' b : ℝ) : ℂ) * flat F H (z.1, z.2.1, b) =
      ((F (z.1, z.2.1) * (R' b * H (z.1, b)) : ℝ) : ℂ) := by
    rw [flat, ← Complex.ofReal_mul]
    congr 1
    ring
  change ((R' z.2.2 : ℝ) : ℂ) * ∫ b, ((R' b : ℝ) : ℂ) * flat F H (z.1, z.2.1, b) ∂J.q.slot 1 z.1 = _
  simp only [h]
  rw [integral_complex_ofReal, integral_const_mul, ← Complex.ofReal_mul, flat, slotReset]
  congr 1
  rw [mul_left_comm]
  rfl

/-- An operator of the ultraproduct acts on the coordinates as soon as it does so on words. -/
theorem embed_of_words (htotal : UniqueCFT.GNS.Spectrum.Wick.Total (wordValue J))
    (A : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) (T : Lp ℂ 2 (D).law →L[ℂ] Lp ℂ 2 (D).law)
    (h : ∀ w : Word ρ π G a U J.codes, ∃ w' : Word ρ π G a U J.codes,
      A (J.ι (wordValue J w)) = J.ι (wordValue J w') ∧
        T ((E).symm (wordValue J w)) = (E).symm (wordValue J w')) (f : Lp ℂ 2 (D).law) :
    A (J.ι (E f)) = J.ι (E (T f)) := by
  let L := A.comp J.ι.toContinuousLinearMap
  let L' := J.ι.toContinuousLinearMap.comp ((E).toLinearIsometry.toContinuousLinearMap.comp
    (T.comp (E).symm.toLinearIsometry.toContinuousLinearMap))
  have hL : L = L' := by
    refine ContinuousLinearMap.ext_on htotal ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', h₁, h₂⟩ := h w
    change A (J.ι (wordValue J w)) = J.ι (E (T ((E).symm (wordValue J w))))
    rw [h₁, h₂, LinearIsometryEquiv.apply_symm_apply]
  have h' := congrArg (fun M => M (E f)) hL
  change A (J.ι (E f)) = J.ι (E (T ((E).symm (E f)))) at h'
  rwa [LinearIsometryEquiv.symm_apply_apply] at h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
