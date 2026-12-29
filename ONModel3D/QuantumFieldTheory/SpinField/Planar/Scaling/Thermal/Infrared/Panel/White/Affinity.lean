module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Clock.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Choice
import Mathlib.Tactic.Linarith

/-! The prediction exponent and prefactor are chosen before the free volume and its temperature. The power exceeds two uniformly throughout the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction
open Scaling.Equator.Window
open Scaling.Equator.Window.Ramp.Budget.Trial
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock (Witness Grid choice)

theorem uniform (ht : Current.BoundedTwist) :
    ∃ p M : ℝ, 2 < p ∧ p < 3 ∧ 1 ≤ M ∧ ∀ b : Length.Band,
      ∀ (o x : Site) (r n : ℕ), 1 ≤ r → 2*r ≤ n → x ∈ move o (box n) →
        (∫ σ, Relay.Distance.square.score b (Spatial.reference b n o) (move o (box (2*n)))
          (move x (box r)) σ ∂(Spatial.reference b n o).toMeasure) ≤ M * ((n:ℝ)/r)^(-p) := by
  obtain ⟨γ,C,K,hg,hc,hk,h⟩ := physical ht
  obtain ⟨a,D,ha,hD,hcross⟩ := Arm.bound ht
  let α := min a (4*γ)
  have hα : 2 < α := lt_min ha (by linarith only [hg])
  obtain ⟨l,β,hβ,hβ',hscale⟩ := choice hα K hk
  obtain ⟨M,hM,hprice⟩ := hscale (((l:ℝ)+1)^2 * ((3+C^2)*D^2)) (by positivity)
  refine ⟨β,M,hβ,hβ',hM,?_⟩
  intro b o x r n hr hn hx
  let Λ := move o (box (128*n))
  obtain ⟨F,G,hf,hg',hu,hv,hw,he⟩ := extract b hr hn hx
  have w : Witness (move x (box r)) (Λ \ move x (box (n-1))) F G :=
    ⟨hf,hg',hu,hv,hw⟩
  rw [he,Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)/r),
    ← Real.inv_rpow (by positivity),inv_div]
  rcases hprice r n hr hn with hs|⟨m,hm,hfit,hs⟩
  · exact (w.small (Spatial.reference b n o)).trans hs
  have hx' := Prediction.gap_le.mpr hx
  have hi : move x (box n) ⊆ Λ := Prediction.move_inside (by omega)
  let g : Grid := ⟨x,Λ,r,n,l,m,hr,by omega,hfit,hi⟩
  exact (Clock.bound b g w (h b) hm hc (min_le_right a (4*γ)) (hcross b) hD
    (min_le_left ..) (by linarith only [ha])).trans hs

/-- The local free comparison in the calibrated length window. -/
theorem first (ht : Current.BoundedTwist) :
    ∃ p M : ℝ, 2 < p ∧ p < 3 ∧ 1 ≤ M ∧ ∀ b : Length.Band,
      ∀ (o x : Site) (r n : ℕ), 1 ≤ r → 2*r ≤ n → x ∈ move o (box n) → (n:ℝ)*m b ≤ 1 →
        (∫ σ, Relay.Distance.square.score b (Spatial.reference b n o) (move o (box (2*n)))
          (move x (box r)) σ ∂(Spatial.reference b n o).toMeasure) ≤ M * ((n:ℝ)/r)^(-p) := by
  obtain ⟨p,M,hp,hp',hM,h⟩ := uniform ht
  exact ⟨p,M,hp,hp',hM,fun b o x r n hr hn hx _ => h b o x r n hr hn hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
