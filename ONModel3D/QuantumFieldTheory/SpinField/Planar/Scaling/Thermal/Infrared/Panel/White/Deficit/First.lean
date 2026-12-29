module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall
import Mathlib.Tactic.Linarith

/-! The mean deficit with a moving center. Replace the larger wall
by an interior one around the probe, then estimate the two harmonics
on that smaller wall with the same mass cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle
open NonGaussian.Qualification (amplitude)
local notation "Ω" => SpinConfiguration 2

private theorem center_mean (b : Length.Band) {n : ℕ} (o : Site) (hn : 1 ≤ n)
    (S C : Finset Site) (hS : S ⊆ move o (box (2*n))) :
    (∫ σ, loss b (move o (box (2*n))) C σ ∂(Spatial.reference b n o).toMeasure) ≤
      ∫ σ, loss b S C σ ∂(Spatial.reference b n o).toMeasure := by
  let F : C(Ω,ℝ) := ⟨_,continuous_loss b S C⟩
  let D := move o (box (2*n))
  rw [show (∫ σ, loss b S C σ ∂(Spatial.reference b n o).toMeasure) =
      ∫ σ, resample b D F σ ∂(Spatial.reference b n o).toMeasure from
        updates_iff.mp (Spatial.updates (b := b) hn o) F]
  refine integral_mono ((continuous_loss ..).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample b D F).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro σ
  exact (compare (Length.in_band b.property).1.le hS σ).trans_eq (integral_updateLaw b D σ F)

private theorem harmonic_change {β : ℝ} (hb : 0 ≤ β) (μ ν : ProbabilityMeasure Ω)
    {D C : Finset Site} (h : C ⊆ D) :
    harmonic β μ D C 1 = harmonic β ν D C 1 := by
  have hd : Disjoint C (D \ C) := Finset.disjoint_sdiff
  have hu := (harmonic_eq hb μ hd 1).trans (harmonic_eq hb ν hd 1).symm
  simpa only [Finset.union_sdiff_of_subset h] using hu

theorem first (ht : Current.BoundedTwist) {K H : ℝ} (hK : 1 ≤ K) (_hH : 0 < H)
    (hw : Wired.Rate K H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (r n : ℕ) (o x : Site),
      1 ≤ r → 2*r ≤ n → x ∈ move o (box n) → (8:ℝ)*n*m b ≤ 1 →
      (∫ σ, loss b (move o (box (2*n))) (move x (box r)) σ
        ∂(Spatial.reference b n o).toMeasure) ≤
        C * (amplitude (XY.freeState b) n / amplitude (XY.freeState b) r) := by
  obtain ⟨D,hD,hd⟩ := Probe.separated ht hK
  obtain ⟨B,hB,hb⟩ := Probe.near ht D
  refine ⟨max B (8*H),hB.trans (le_max_left ..),fun b r n o x hr hn hx hm => ?_⟩
  have h := Length.in_band b.property
  have hmn : (n:ℝ)*m b ≤ 1 := by
    linarith only [hm,mul_nonneg (Nat.cast_nonneg n) (m_nonneg h)]
  have hp := (Length.Return.Active.band b).amplitude_pos
  have hp' := div_pos (hp n) (hp r)
  rcases le_total n (D*r) with he|he
  · refine le_trans ?_ ((hb b r n hr (by omega) he hmn).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hp'.le))
    have hv := continuous_loss b (move o (box (2*n))) (move x (box r))
    refine (integral_mono (hv.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const (1:ℝ)) (fun _ => (loss_bound ..).2)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  let μ := Spatial.reference b n o
  let A := move x (box r)
  let S := move x (box n)
  have hS : S ⊆ move o (box (2*n)) :=
    Prediction.move_inside (by have h' := Prediction.gap_le.mpr hx; omega)
  have hΛ : neighborhood S ⊆ move o (box (128*n)) :=
    (Prediction.surround x n).trans (Prediction.move_inside (by
      have h' := Prediction.gap_le.mpr hx
      omega))
  have hi := cube_inside x (show r ≤ n by omega)
  have hj : neighborhood A ⊆ move o (box (128*n)) :=
    (Prediction.surround x r).trans (Prediction.move_inside (by
      have h' := Prediction.gap_le.mpr hx
      omega))
  have hv : InRegion b S μ := by
    intro A hA
    exact updates_iff.mpr (integral_resample_of_interior b
      ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors hA).trans hΛ)
      0 XY.aligned)
  have hu := Invariant.local_free (b:ℝ) hj
  have hw' := Quarter.local_free h.1.le hi hΛ
  have ht' : 0 < harmonic b μ S A 1 := by
    rw [harmonic_change h.1.le μ (XY.freeState b) hi]
    exact Probe.positive ht b x r n hr (by omega) hm
  obtain ⟨h₁,h₂⟩ := hw b x r n hr (by omega) hmn μ
  have hh : harmonic b μ S A 1 ≤ 1/8 := by
    have huv := h₁.trans (hd b r n hr he hmn)
    linarith only [huv]
  have hmg := mean h.1.le hu hv hi ht' (peak_upper h.1.le μ hi hh hw').2
  have h₀ := center_mean b o (by omega : 1 ≤ n) S A hS
  exact ((h₀.trans hmg).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans
    ((mul_assoc (8:ℝ) H _).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hp'.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit
