module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Exchange

/-! The rotation of a row of angular digits changes the large
box energy by precisely its Gibbs weight. All changed bonds lie
strictly inside the large box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Critical.Cut (box_subset)

private theorem changed_inside (hs : Within h s) {b : LatticeBond}
    (hb : b ∈ incidentBonds (area s)) : crossing b ∈ incidentBonds (box h) := by
  have ha : ∀ v ∈ area s, exchange v ∈ box h := fun v hv => (Finset.mem_filter.mp (hs _ hv)).1
  rw [mem_incident,crossing_target]
  exact (mem_incident.mp hb).imp (ha _) (ha _)

theorem energy_change (hh : 1 ≤ h) (hs : Within h s) (B : Gate x y) (σ : SpinConfiguration 2) :
    Positive.energy h (Positive.project h (oriented (B.change σ))) =
      CenterPlane.changeWeight betaChi (area s) B.rot σ *
        Positive.energy h (Positive.project h (oriented σ)) := by
  let U := box (4*(2*h))
  let R (τ : SpinConfiguration 2) := field U 0 (Positive.project h (oriented τ))
  let E (τ : SpinConfiguration 2) (b : LatticeBond) := ⟪R τ b.1,R τ (target b)⟫_ℝ
  have he (τ : SpinConfiguration 2) : Positive.energy h (Positive.project h (oriented τ)) =
      Real.exp (betaChi * ∑ b ∈ incidentBonds U, E τ b) := rfl
  have hu : neighborhood (box h) ⊆ U :=
    (Critical.Activation.neighborhood_box h).trans (box_subset (by omega))
  have ha (τ : SpinConfiguration 2) (v : Site) (hv : exchange v ∈ U) :
      R τ (exchange v) = (τ v).val := by
    simp only [R,field,dite_eq_left hv,Positive.project,oriented,Function.comp_apply,twice]
  have hb (b : LatticeBond) (h₁ : b ∈ incidentBonds (area s)) (τ : SpinConfiguration 2) :
      E τ (crossing b) = bondValue 2 b τ := by
    obtain ⟨h₂,h₃⟩ := endpoints_mem (changed_inside hs h₁)
    rw [crossing_target] at h₃
    unfold E
    rw [crossing_target,show (crossing b).1 = exchange b.1 from rfl,
      ha _ _ (hu h₂),ha _ _ (hu h₃)]
    rfl
  have hout (v : Site) (hv : exchange v ∉ area s) : R (B.change σ) v = R σ v := by
    by_cases h' : v ∈ U
    · simp only [R,field,dite_eq_left h',Positive.project,oriented,Function.comp_apply,
        Gate.change,CenterPlane.turn,ite_eq_right hv]
    simp only [R,field,dite_eq_right h']
  have hj : Function.Injective crossing := Function.LeftInverse.injective crossing_twice
  have hk : (incidentBonds (area s)).image crossing ⊆ incidentBonds U := by
    intro b h₁
    obtain ⟨e,h₂,rfl⟩ := Finset.mem_image.mp h₁
    exact incident_mono ((subset_neighborhood _).trans hu) (changed_inside hs h₂)
  rw [he,he,CenterPlane.changeWeight_apply,← Real.exp_add,← mul_add]
  apply congrArg Real.exp
  apply congrArg (betaChi * ·)
  rw [← sub_eq_iff_eq_add,Pressure.energy_apply,Pressure.energy_apply,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset hk,Finset.sum_image hj.injOn]
  · refine Finset.sum_congr rfl fun b h₁ => ?_
    rw [hb _ h₁,hb _ h₁]
    rfl
  intro b _ h₁
  have he' : crossing b ∉ incidentBonds (area s) :=
    fun h₂ => h₁ (Finset.mem_image.mpr ⟨crossing b,h₂,crossing_twice b⟩)
  rw [mem_incident,crossing_target,not_or] at he'
  unfold E
  rw [hout _ he'.1,hout _ he'.2,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
