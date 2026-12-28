module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Level
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Fixed
import UniqueCFT.Analysis.Multiplicative

/-! Fixed points of the thermally normalized dilation have an intrinsic
power law. The argument uses the axial normalization throughout, so
the scaling exponent of the full field is the one read from its pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory
open Equator.Orbit (pullLaw)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C Δ : ℝ}

private theorem compensation (t : ℝ) (ht : 0 < t) (Δ : ℝ) :
    (t⁻¹) ^ (Δ - 3) * ((Real.sqrt (t ^ (-2 * Δ)))⁻¹ * (t ^ 3)⁻¹) = 1 := by
  rw [mul_comm, mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le,
    ← Real.rpow_natCast t 3, ← Real.rpow_neg ht.le, ← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_add ht, ← Real.rpow_add ht]
  push_cast
  convert Real.rpow_zero t using 2
  ring

private theorem scales_of_power (h : ∀ t, action t P = P)
    (hp : ∀ t > (0 : ℝ), profile P t = t ^ (-2 * Δ)) : Scales P Δ := by
  intro r
  let t := -Real.log r.val
  have he : (⟨(Real.exp t)⁻¹, inv_pos.mpr (Real.exp_pos t)⟩ : Spacing) = r := by
    apply Subtype.ext
    simp only [t, Real.exp_neg, Real.exp_log r.property, inv_inv]
  change pullLaw r P = P.map (fun ω => r.val ^ (Δ - 3) • ω)
  have hm := congrArg (fun W : FieldLaw 2 => W.map (fun ω => r.val ^ (Δ - 3) • ω)) (h t)
  have hc := compensation _ (Real.exp_pos t) Δ
  have he' : (Real.exp t)⁻¹ = r.val := congrArg Subtype.val he
  rw [he'] at hc
  rw [action_pull, he, map_smul_map_smul, hp _ (Real.exp_pos t), hc] at hm
  simp only [one_smul] at hm
  exact (show (pullLaw r P).map (fun ω => ω) = pullLaw r P from
    ProbabilityMeasure.toMeasure_injective Measure.map_id).symm.trans hm

theorem Growth.scales_of_fixed (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ family S) (h : ∀ t, action t P = P) :
    Scales P (axisDimension P) := by
  have ho := hg.orbit hη hc hC hS hP
  have hpos (t) := ho.strict.positive _ (Real.exp_pos t)
  have hw : Continuous (fun t => profile P (Real.exp t)) := by
    refine continuous_iff_seqContinuous.mpr fun u t ht => ?_
    exact hg.moving_profile hη hc hS (Y := fun _ => P) (fun _ => hP) tendsto_const_nhds
      (Real.exp_pos t) (fun _ => Real.exp_pos _) ((Real.continuous_exp.tendsto t).comp ht)
  obtain ⟨b, a, z, hr⟩ := hP
  have hm (s t : ℝ) : profile P (Real.exp (s + t)) =
      profile P (Real.exp s) * profile P (Real.exp t) := by
    have he := hr.profile_zoom hS hg hη hc (Real.exp_pos t) (hpos t) (Real.exp_pos s)
    rw [show Infrared.zoom P (profile P) (Real.exp t) = P from h t] at he
    rw [Real.exp_add]
    exact ((eq_div_iff (hpos t).ne').mp he).symm
  obtain ⟨d, hd⟩ := UniqueCFT.exists_exp_of_measurable_mul _ hw.measurable hpos hm
  have he : -2 * axisDimension P = d := by
    rw [axisDimension, hd 1, Real.log_exp]
    ring
  refine scales_of_power h fun t ht => ?_
  rw [he, Real.rpow_def_of_pos ht, ← hd, Real.exp_log ht]

theorem Growth.fixed_iff_scales (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ family S) :
    (∀ t, action t P = P) ↔ ∃ d : ℝ, Scales P d :=
  ⟨fun h => ⟨_, hg.scales_of_fixed hη hc hC hS hP h⟩,
    fun ⟨_, h⟩ => hg.fixed_of_scales hη hc hC hS hP h⟩

theorem Growth.axisDimension_eq (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ family S) (hd : Scales P Δ) :
    axisDimension P = Δ := by
  have ho := hg.orbit hη hc hC hS hP
  refine ho.axisDimension_eq ?_ hd
  refine ⟨fun n : ℕ => Real.exp n, Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop, ?_⟩
  exact tendsto_const_nhds.congr fun n => (hg.fixed_of_scales hη hc hC hS hP hd n).symm

theorem Growth.continuousOn_axisDimension (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hS : IsRawField S) :
    ContinuousOn axisDimension (family S) := by
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  have hp (Y) (hY : Y ∈ family S) : profile Y (Real.exp 1) ≠ 0 :=
    ((hg.orbit hη hc hC hS hY).strict.positive _ (Real.exp_pos _)).ne'
  have hu : ContinuousOn (fun Y => profile Y (Real.exp 1)) (family S) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u Y h
    exact hg.moving_profile hη hc hS (Y := fun i => (u i).val)
      (fun i => (u i).property) (tendsto_subtype_rng.mp h) (Real.exp_pos 1)
      (fun _ => Real.exp_pos 1) tendsto_const_nhds
  exact ((hu.log hp).neg).div_const 2

theorem Growth.compact_scaling (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hS : IsRawField S) :
    IsCompact {Y | Y ∈ family S ∧ ∃ Δ : ℝ, Scales Y Δ} := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hk := hg.compact_family hη hc hS
  have he : {Y | Y ∈ family S ∧ ∃ Δ : ℝ, Scales Y Δ} = Equator.fixed (family S) action := by
    ext Y
    exact and_congr_right fun hY => (hg.fixed_iff_scales hη hc hC hS hY).symm
  rw [he]
  exact hk.of_isClosed_subset (Equator.Law.Evolution.fixed_closed
    (hg.continuousOn_action hη hc hC hS) hk.isClosed) fun _ hY => hY.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
