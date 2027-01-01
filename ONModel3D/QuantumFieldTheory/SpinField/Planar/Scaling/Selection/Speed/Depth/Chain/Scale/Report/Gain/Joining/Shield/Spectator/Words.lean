module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.FixedWord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interior and inverted templates have uniformly bounded replacements, measured on opposite sides of the original wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open NonGaussian.Threshold (axial axial_pos axial_antitone boxDensity boxSum_mono)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth growth_of_contact)
open Equator.Rigid (axialUnit axialUnit_exact)
open Stress.Fixed
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous hole)
open Thermal.Dose (arm)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : Spacing}
    {α C L H : ℝ} {q m : ℕ}

open Stress.Fixed.Construction.ContactGrid (spinWord)
open QFTInfra.Foundation (Point)
open Speed.Depth.Radial.Magnetic.Word
variable {P D : Set Site} {F : Observable} {K : ℝ} {n : ℕ}

open Network.Eliminate (Label sampleMesh)
open Network.Eliminate.Sample (innerWord outerWord innerWord_apply sites outsideSites)
open Stress (position)
open Collision (cell)
open Stress.Insertion.Radial (Word)
variable {R : Spacing} {u v : ℝ} {a : ℕ → Spacing}

variable (hν : IsFreeBoundaryState betaChi ν) {Δ : ℝ}

theorem inner_word (R : Spacing) (hv : v < R.val) (w : Label u v) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop, Local ν (box k)
      (innerWord hν (sampleMesh R k) k w.val).val D := by
  have ha := Network.Eliminate.vanishing R
  have hr := Network.Eliminate.radius_limit R
  have hs (i) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ k : ℕ in atTop,
      ∀ y : Site, dist (position (sampleMesh R k) y) (w.val.point i) < 2*t → y ∈ box k := by
    have h₀ := ((Collision.norm_le_radius _).trans_lt (w.property i).2).trans hv
    have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [((hz.const_mul 2).add_const ‖w.val.point i‖).eventually_lt_const
      (show 2*0 + ‖w.val.point i‖ < R.val by simpa using h₀)] with t ht
    filter_upwards [hr.eventually_const_lt ht] with k hk y hy
    apply mem_box_norm.mpr
    apply (mul_le_mul_iff_right₀ (sampleMesh R k).property).mp
    have hu : ‖position (sampleMesh R k) y‖ = (sampleMesh R k).val * ‖y‖ := norm_sample_site _ y
    rw [← hu]
    rw [dist_eq_norm] at hy
    exact ((norm_le_norm_sub_add (position (sampleMesh R k) y) _).trans
      (add_le_add hy.le le_rfl)).trans hk.le
  obtain ⟨D,hD,hh⟩ := fixed_word hν ha _ w.val.distinct w.val.label (fun k => box k) hs
  refine ⟨D,hD,?_⟩
  filter_upwards [hh,Network.Eliminate.Sample.inner_sites ha hr hv w] with k hk he
  rw [innerWord_apply hν he]
  exact hk

theorem outer_word (R : Spacing) (hr : R.val < 1/2) (w : Word) (Δ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop, Local ν (box k : Set Site)ᶜ
      (outerWord hν (sampleMesh R k) Δ w).val D := by
  have ha := Network.Eliminate.vanishing R
  have hs (i) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ k : ℕ in atTop,
      ∀ y : Site, dist (position (sampleMesh R k) y) (w.outer i) < 2*t →
        y ∈ (box k : Set Site)ᶜ := by
    have h₀ : R.val < ‖w.outer i‖ := by
      have hh : 1 < 2 * ‖w.outer i‖ := (w.outside i).trans_le (Collision.Ring.radius_le_two_norm _)
      linarith only [hr,hh]
    have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [(hz.const_mul 2).eventually_lt_const
      (show 2*0 < ‖w.outer i‖ - R.val by linarith only [h₀])] with t ht
    filter_upwards [(Network.Eliminate.radius_limit R).eventually_lt_const
      (show R.val < ‖w.outer i‖ - 2*t by change 2*t < _ at ht; linarith only [ht])] with k hk y hy
    intro h
    have hu : ‖position (sampleMesh R k) y‖ ≤ (sampleMesh R k).val * k := by
      rw [show ‖position (sampleMesh R k) y‖ = (sampleMesh R k).val * ‖y‖ from norm_sample_site _ y]
      exact mul_le_mul_of_nonneg_left (mem_box_norm.mp h) (sampleMesh R k).property.le
    rw [dist_comm,dist_eq_norm] at hy
    linarith only [hy,hu,hk,norm_le_norm_sub_add (w.outer i) (position (sampleMesh R k) y)]
  obtain ⟨D,hD,hh⟩ := fixed_word hν ha _ w.outer_distinct w.label
    (fun k => (box k : Set Site)ᶜ) hs
  exact ⟨|(w.scale Δ)⁻¹| * D,by positivity,hh.mono fun _ h => h.smul _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
