module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift
import Mathlib.Tactic.Linarith

/-! First moment of the even-channel Hellinger loss on a translated
free cube. Stop the two bond records at the first successful scales,
with a common finite number of levels for all ratios of radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction

theorem first (ht : Current.BoundedTwist) {γ C : ℝ} {K : ℕ}
    (hg : 1/2 < γ) (hc : 1 ≤ C) (hk : 2 ≤ K) (h : Contract γ C K) :
    ∃ β M : ℝ, 2 < β ∧ β < 3 ∧ 1 ≤ M ∧
      ∀ (o x : Site) (r n : ℕ), 1 ≤ r → 2*r ≤ n → x ∈ move o (box n) →
        (∫ σ, Relay.Distance.square.field (Spatial.reference n o) r n o x σ
          ∂(Spatial.reference n o).toMeasure) ≤ M * ((r:ℝ)/n)^β := by
  obtain ⟨a,D,ha,hD,hcross⟩ := Arm.bound ht
  let α := min a (4*γ)
  have hα : 2 < α := lt_min ha (by linarith only [hg])
  obtain ⟨l,β,hβ,hβ',hscale⟩ := choice hα K hk
  obtain ⟨M,hM,hprice⟩ := hscale (((l:ℝ)+1)^2 * ((3+C^2)*D^2)) (by positivity)
  refine ⟨β,M,hβ,hβ',hM,?_⟩
  intro o x r n hr hn hx
  let Λ := move o (box (128*n))
  obtain ⟨F,G,hf,hg',hu,hv,hw,he⟩ := Shift.extract hr hn hx
  have w : Witness (move x (box r)) (Λ \ move x (box (n-1))) F G :=
    ⟨hf,hg',hu,hv,hw⟩
  rw [he]
  rcases hprice r n hr hn with hs|⟨m,hm,hfit,hs⟩
  · exact (w.small (Spatial.reference n o)).trans hs
  have hx' := Prediction.gap_le.mpr hx
  have hi : move x (box n) ⊆ Λ := Prediction.move_inside (by omega)
  let g : Grid := ⟨x,Λ,r,n,l,m,hr,by omega,hfit,hi⟩
  exact (g.bound w h hm hc (min_le_right a (4*γ)) hcross hD
    (min_le_left ..) (by linarith only [ha])).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
