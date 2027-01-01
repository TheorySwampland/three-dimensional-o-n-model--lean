module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Unit

/-! Select all one-leg constants before the word, the radius and the restart depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Survey (axis)
open StatisticalMechanics (shift)
open Real
open Meet.Marker (Second word)
open Meet.Calibration (Ratio)
variable {x : Site} {D : ℕ} {η u : ℝ} {F G : Observable}

open Equator.Rigid (axialUnit axialUnit_exact)
open Critical.Interaction
open Recovery.Letter
variable {Z a P W E T c : ℝ} {i : Fin 2} {l' : ℕ}

open Filter
variable {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {q : Spacing}

set_option maxHeartbeats 900000 in
theorem uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (h : Correct ν ψ e ξ τ) (K : ℝ) :
    ∃ α > (0:ℝ), ∃ B ≥ (1:ℝ), ∃ d ≥ 1, Tariff hν ψ e ξ τ K α B d := by
  obtain ⟨α,C,U,a,g,hu,ha,hprice⟩ := h
  obtain ⟨D,hD,J,hJ,hs⟩ := strong (k := 1) le_rfl (by decide)
  obtain ⟨T,hT,ht'⟩ := displaced g ht
  obtain ⟨s,hs'⟩ := eventually_atTop.1 ht'
  obtain ⟨H,hH,hp⟩ := Thermal.Exclusion.Wall.Prediction.pin ht
  obtain ⟨M,hM,hc⟩ := Single.center_upper g hH hp
  let d := max 2 (max D s)
  let W := 2*(C*K)
  let F := J * (C * (1+M*U+U))
  let B := max 1 (max (2*C*W/a) (max (M*(C*3)*W) (2*(W*F/a+W*T))))
  have h₁ : 2*C*W/a ≤ B := (le_max_left ..).trans (le_max_right ..)
  have h₂ : M*(C*3)*W ≤ B := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₃ : 2*(W*F/a+W*T) ≤ B := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₄ : 2 ≤ d := le_max_left ..
  have h₅ : D ≤ d := (le_max_left ..).trans (le_max_right ..)
  have h₆ : s ≤ d := (le_max_right ..).trans (le_max_right ..)
  have hC := g.constant_pos
  refine ⟨α,g.pos,B,le_max_left ..,d,by omega,?_⟩
  intro A _ l X hl hx N r q η hn hr hq hq' he he'
  have hl' : 1 ≤ l := by omega
  have hlN : l ≤ N := (Nat.le_mul_of_pos_left _ (by omega : 0 < d)).trans hn
  have hn' : 2 ≤ N := by omega
  obtain ⟨b,hb,hfit⟩ := hprice X hl' hx
  have hb' := pos_of_mul_pos_left (ha.trans_le hb) (leg_pos hν l).le
  refine priced hν g hl' hn' hlN hr ha hb' hb (unit_bound hν q g (by omega) hq hq') hM hc
    (by unfold F; positivity : 0 ≤ F) hT.le _ ?_
    (hs' N (by omega) r hr) he he' h₁ h₂ h₃
  intro i
  have hu' := (hfit l le_rfl).1
  have ht₁ := residual hs hD g hc hM (h₅.trans hl)
    ((Nat.mul_le_mul_right l h₅).trans hn) (hx.1.vector.continuous i)
    (hx.1.vector.support i) (hx.1.marker.bound i) hu' hu i (fun n h => (hfit n h).2 i)
  rw [← mul_assoc J] at ht₁
  exact ht₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
