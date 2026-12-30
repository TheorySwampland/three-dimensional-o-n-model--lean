module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Advance.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Probe
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Linarith

/-! The real part of a plane vector, turned to the plane of the wall
readings. The forecast of a real reading is mapped to the wave of the same
reading. A plane vector which is almost fixed by complex conjugation keeps
almost all of its norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity

open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality
open Filter MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed
open Stiffness.Markov (reindex)
open Recovery.Plane (face)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested nested_le toWhole family)
open Equator.Plane.Bridge (Config)
open Selection.Network.Eliminate.Origin.Outside
open Thermal.Exclusion.Detection.Mixing
open Thermal.Exclusion.Detection.Positive.Cross (Space wave)
open Thermal.Exclusion.Wall (vacuum)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

/-- Conjugation of the plane functions at every mesh. -/
def wholes (ν : ProbabilityMeasure Config) (i : ℕ) : Conjugation (family ν i) := whole ν

private theorem push_real (x : Ultra.sections (family ν)) :
    Plane.push ν (rows (wholes ν) x) = rows layer (Plane.push ν x) := by
  apply Subtype.ext
  funext p
  have hr : Reality.Real (whole ν) (layer p) (Plane.restrict ν p) :=
    align_real (fun z => atom_real z) (fun z => sample_real p z)
  exact (hr (x.val p.1)).symm

/-- The embedding of the whole plane into the layers is real. -/
theorem embed_real {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) (x : Ultra.Space U (family ν)) :
    Plane.embed hν hv (limitAct (wholes ν) U x) = limitAct layer V (Plane.embed hν hv x) := by
  have h := (Ultra.dense_vector U (E := family ν)).equalizer
    (g := fun x => Plane.embed hν hv (limitAct (wholes ν) U x))
    (h := fun x => limitAct layer V (Plane.embed hν hv x))
    ((Plane.embed hν hv).continuous.comp (limitAct (wholes ν) U).continuous)
    ((limitAct layer V).continuous.comp (Plane.embed hν hv).continuous) (funext fun x => by
      simp only [Function.comp_apply]
      rw [limit_vector, Plane.embed_vector, Plane.embed_vector, limit_vector, push_real])
  exact congrFun h x

theorem toWhole_real {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    (x : Hilbert hν (nested_le U hW) ht) :
    toWhole hν hW ht ((Reality.plane hν (nested_le U hW) ht).act x) =
      limitAct (wholes ν) U (toWhole hν hW ht x) := by
  apply (Plane.embed hν (nested_le U hW)).injective
  rw [Plane.embed_toWhole, embed_real, Plane.embed_toWhole]
  rfl

include hν in
theorem back_preserving :
    MeasurePreserving (reindex (N := 2) (turn 0).symm) vacuum ν.toMeasure := by
  have hν₀ := free_unique hν NonGaussian.Threshold.free_at_chi
  have h := turn_preserving hν 0
  have hm : Measurable (reindex (N := 2) (turn 0).symm) := (reindex (turn 0).symm).measurable
  have he : reindex (N := 2) (turn 0).symm ∘ reindex (turn 0) = id := by
    funext σ
    funext x
    change σ (turn 0 ((turn 0).symm x)) = σ x
    rw [Equiv.apply_symm_apply]
  refine ⟨hm, ?_⟩
  rw [show vacuum = ν.toMeasure by rw [hν₀]]
  conv_lhs => rw [← h.map_eq]
  rw [Measure.map_map hm h.measurable, he, Measure.map_id]

/-- The real part of a plane vector in the coordinates of the wall readings. -/
def carry : Whole ν →ₗ[ℝ] Space :=
  (Lp.compMeasurePreservingₗ ℝ (reindex (N := 2) (turn 0).symm) (back_preserving hν)).comp
    ((Complex.reCLM.compLpL 2 ν.toMeasure).toLinearMap.comp
      ((lpMeas ℂ ℂ face 2 ν.toMeasure).subtype.restrictScalars ℝ))

theorem carry_ae (w : Whole ν) :
    ⇑(carry hν w) =ᵐ[vacuum] fun σ => (w.val (reindex (turn 0).symm σ)).re := by
  have hp := back_preserving hν
  refine (Lp.coeFn_compMeasurePreserving (Complex.reCLM.compLpL 2 ν.toMeasure w.val) hp).trans ?_
  exact hp.quasiMeasurePreserving.ae_eq_comp (Complex.reCLM.coeFn_compLpL w.val)

theorem carry_wave (h : ℕ) (X : Thermal.Exclusion.Wall.Observable) (hX : IsBoundedObservable X) :
    carry hν (V ν h X hX) = wave h X := by
  rw [← Purify.read_eq]
  apply Lp.ext
  have hp := (back_preserving hν).quasiMeasurePreserving
  have h₁ := hp.ae_eq_comp (V_ae ν h X hX)
  have h₂ := hp.ae_eq_comp (turn_prediction hν h X)
  filter_upwards [carry_ae hν (V ν h X hX), h₁, h₂] with σ hσ h₁ h₂
  rw [hσ]
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, Complex.ofReal_re, h₂]
  congr 1
  funext x
  change σ ((turn 0).symm (turn 0 x)) = σ x
  rw [Equiv.symm_apply_apply]

private theorem real_norm (w : Whole ν) :
    ‖carry hν w‖ = ‖Complex.reCLM.compLpL 2 ν.toMeasure w.val‖ :=
  Lp.norm_compMeasurePreserving _ (back_preserving hν)

theorem carry_le (w : Whole ν) : ‖carry hν w‖ ≤ ‖w‖ := by
  rw [real_norm]
  change _ ≤ ‖w.val‖
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Complex.reCLM.coeFn_compLpL w.val] with σ hσ
  rw [hσ]
  exact Complex.abs_re_le_norm _

/-- Conjugation measures the loss of norm in the real part. -/
theorem le_carry (w : Whole ν) : ‖w‖ ≤ ‖carry hν w‖ + ‖w - (whole ν).act w‖ := by
  let a : Whole ν := (1/2:ℂ) • (w + (whole ν).act w)
  have ha : ‖a‖ ≤ ‖carry hν w‖ := by
    rw [real_norm]
    change ‖a.val‖ ≤ _
    refine Lp.norm_le_norm_of_ae_le ?_
    let s : Lp ℂ 2 ν.toMeasure := ((whole ν).act w).val
    have hs : ⇑s =ᵐ[ν.toMeasure] fun σ => conj (w.val σ) := Reality.square_ae ν.toMeasure w.val
    have h₁ : a.val = (1/2:ℂ) • (w.val + s) := rfl
    rw [h₁]
    filter_upwards [Complex.reCLM.coeFn_compLpL w.val,
      Lp.coeFn_smul (1/2:ℂ) (w.val + s), Lp.coeFn_add w.val s, hs] with σ h₂ h₃ h₄ h₅
    rw [h₂, h₃, Pi.smul_apply, h₄, Pi.add_apply, h₅, Complex.add_conj]
    refine le_of_eq ?_
    rw [smul_eq_mul, show (1/2:ℂ) * ((2 * (w.val σ).re : ℝ) : ℂ) = ((w.val σ).re : ℂ) by
      push_cast; ring, Complex.norm_real]
    rfl
  have hb : ‖w - a‖ ≤ ‖w - (whole ν).act w‖ := by
    have he : w - a = (1/2:ℂ) • (w - (whole ν).act w) := by
      unfold a
      module
    rw [he, norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    norm_num
  have hc := norm_add_le a (w - a)
  rw [add_sub_cancel] at hc
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity
end
