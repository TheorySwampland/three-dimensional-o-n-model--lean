module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Leg
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! An ordinary leg is one lattice coordinate normalized in its own
physical unit. A common prediction bound holds on all retained units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory
open Equator.Rigid (axialUnit)
open Network.Eliminate.Wall (Test)
open Meet.Weight (actual)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {s₀ ℓ β : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

def leg (hν : IsFreeBoundaryState betaChi ν) (R : Spacing) (T : ℝ) (r : Spacing) (i : Fin 2) :
    Test (Wall.radius R T r.val) :=
  ⟨fun σ => (axialUnit hν (Identify.leg_mesh (spacing T) r)).val * (σ 0).val i,
    (coordinate_bounded 0 i).smul _,by
      intro σ τ he
      exact congrArg (fun z : Spin 2 =>
        (axialUnit hν (Identify.leg_mesh (spacing T) r)).val * z.val i)
        (he 0 (mem_box_norm.mpr (by simp)))⟩

theorem leg_spacing (T : ℝ) (r : Spacing) :
    spacing (T + Real.log r.val) = Identify.leg_mesh (spacing T) r := by
  apply Subtype.ext
  change Real.exp (-(T + Real.log r.val)) = r.val⁻¹ * Real.exp (-T)
  rw [Real.exp_neg,Real.exp_add,Real.exp_log r.property,mul_inv,mul_comm,Real.exp_neg]

theorem leg_radius (R : Spacing) (T : ℝ) (r : Spacing) :
    ⌊R.val * (spacing (T + Real.log r.val)).val⁻¹⌋₊ = Wall.radius R T r.val := by
  change ⌊R.val * (Real.exp (-(T + Real.log r.val)))⁻¹⌋₊ = _
  rw [Real.exp_neg,inv_inv,Real.exp_add,Real.exp_log r.property,mul_comm (Real.exp T)]
  rfl

theorem one_leg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (R : Spacing) :
    ∃ K ≥ (1:ℝ), ∃ U ∈ 𝓝 Q, ∀ᶠ t : ℝ in atTop,
      law ν S (probeUnit ν S p) (spacing t) ∈ U →
      ∀ i : Fin 2, prediction (fun σ => (axialUnit hν (spacing t)).val * (σ 0).val i)
        ⌊R.val * (spacing t).val⁻¹⌋₊ ≤ K := by
  let Y := fun t => law ν S (probeUnit ν S p) (spacing t)
  have : (atTop ⊓ comap Y (𝓝 Q)).IsCountablyGenerated := by
    have hc := ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
    rw [visit_eq_of_extract hc]
    · infer_instance
    · exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
        (congrArg ProbabilityMeasure.toMeasure h)
    intro b hb
    have hv : Vanishing (spacing ∘ b) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hb
    obtain ⟨k,P,hk,hl,_⟩ := probe_extract hν hS hp hv
    exact ⟨k,P,hk,hl.1⟩
  obtain ⟨K,_,hK⟩ := Eliminate.Sample.leg hν hS hp hQ R.property
  have he : ∀ᶠ t in atTop ⊓ comap Y (𝓝 Q), ∀ i : Fin 2,
      prediction (fun σ => (axialUnit hν (spacing t)).val * (σ 0).val i)
        ⌊R.val * (spacing t).val⁻¹⌋₊ ≤ K := by
    refine eventually_iff_seq_eventually.mpr fun b hb => ?_
    obtain ⟨ht,hl⟩ := tendsto_inf.mp hb
    have ha : Vanishing (spacing ∘ b) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    have hy := tendsto_comap_iff.mp hl
    exact hK ha hy (Construction.floor_radius ha R.property).2
  obtain ⟨I,hI,_,⟨U,hU,hj⟩,hh⟩ := mem_inf_iff_superset.mp he
  exact ⟨max 1 K,le_max_left _ _,U,hU,Eventually.mono hI fun t ht hu i =>
    (hh ⟨ht,hj hu⟩ i).trans (le_max_right _ _)⟩

theorem legs (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (R : Spacing) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hH : Envelope H ℓ) (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J) :
    ∃ K ≥ (1:ℝ), ∀ L : ℝ, ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∀ r : Spacing,
      Real.exp (-(L * actual w J n)) ≤ r.val → r.val ≤ Real.exp (L * actual w J n) →
      ∀ i : Fin 2, prediction (leg hν R (time s₀ ℓ n) r i).val
        (Wall.radius R (time s₀ ℓ n) r.val) ≤ K := by
  obtain ⟨K,hK,U,hU,h⟩ := one_leg hν hS hp hQ R
  refine ⟨K,hK,fun L => ?_⟩
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  obtain ⟨D,hD⟩ := exists_nat_gt (L/ℓ)
  have hd := (div_lt_iff₀' hℓ).mp hD
  filter_upwards [(Wall.depth_time hw hc inf_le_left s₀ hℓ L).eventually_ge_atTop t,
    hc.physical hw hℓ (visits hν hS hp hℓ hβ hH hv hU) D] with n hn hs r h₁ h₂ i
  let T := time s₀ ℓ n
  have hlo := (Real.le_log_iff_exp_le r.property).mpr h₁
  have hhi := (Real.log_le_iff_le_exp r.property).mpr h₂
  have h₃ : t ≤ T + Real.log r.val := hn.trans (by rw [sub_eq_add_neg]; exact add_le_add le_rfl hlo)
  have hf := ht _ h₃ (hs _ (by
    rw [add_sub_cancel_left,Nat.cast_mul,← mul_assoc]
    exact (abs_le.mpr ⟨hlo,hhi⟩).trans (mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg _)))) i
  rw [leg_radius,leg_spacing] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
