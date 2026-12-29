module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Sign.Equivalent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual magnetic answer is read at twice its window radius.
A larger resampling recovers the same mean used in the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (leg)
open Stress.Fixed.Gap.Report (Test)
open White.Energy
local notation "Ω" => SpinConfiguration 2

def response (b : Length.Band) (o : Site) (l d : ℕ) :=
  Mean.read b (move o (box d)) (Relay.offset o l) (1 / leg (XY.freeState b) l)

def pilot (b : Length.Band) (o : Site) (l : ℕ) := response b o l (2*l)

theorem continuous_response (b : Length.Band) (o : Site) (l d : ℕ) (i : Fin 2) :
    Continuous fun σ => response b o l d σ i := Mean.continuous_read _ _ _ _ _

theorem response_local (b : Length.Band) (o : Site) {l d : ℕ} (h : l ≤ d)
    (θ : ℝ) (i : Fin 2) :
    let D := move o (box d)
    DependsOn (fun σ => θ * response b o l d σ i) (↑(neighborhood D \ D) : Set Site) := by
  intro D σ τ he
  exact congrArg (θ * ·) (Mean.read_on_boundary b
    ((Relay.offset_subset o l).trans (Relay.cube_inside o h)) he _ i)

theorem update_pilot (b : Length.Band) (o : Site) {l d : ℕ} (h : 2*l ≤ d) :
    response b o l d = fun σ i =>
      update b (move o (box d)) (fun τ => pilot b o l τ i) σ :=
  funext fun σ => funext fun i =>
    (Mean.read_average b (Relay.cube_inside o h) _ _ σ i).symm

theorem bounded (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (b : Length.Band) (o : Site) (l : ℕ), 1 ≤ l →
      (l:ℝ)*m b ≤ 1 → ∀ θ : ℝ, 0 < θ → θ*B ≤ 1 →
        ∀ i, Test (fun σ => θ * pilot b o l σ i) 1 := by
  obtain ⟨B,hB,h⟩ := Pilot.arm ht
  refine ⟨B,hB,fun b o l hl hm θ hθ hu i => ⟨measurable_const.mul
    (continuous_response b o l (2*l) i).measurable,?_⟩⟩
  intro σ
  rw [abs_mul,abs_of_pos hθ]
  exact (mul_le_mul_of_nonneg_left (h b o l hl hm σ i) hθ.le).trans hu

theorem bounded_response {b : Length.Band} {o : Site} {l d : ℕ} {θ : ℝ}
    (h : 2*l ≤ d) (hp : ∀ i, Test (fun σ => θ * pilot b o l σ i) 1) (i : Fin 2) :
    Test (fun σ => θ * response b o l d σ i) 1 := by
  rw [update_pilot b o h]
  have hh := update_test b (move o (box d)) (hp i)
  unfold update at hh ⊢
  simpa only [integral_const_mul] using hh

theorem signal_ratio {s l d a K H θ : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hd : 0 < d) (hK : 0 < K) (hθ : 0 < θ)
    (ha : d/l ≤ K*a) (he : 128 * H * K * l ≤ θ * s) :
    0 < a ∧ 128 * (H*d/s) ≤ θ*a := by
  have hn := div_pos hd hl
  refine ⟨pos_of_mul_pos_right (hn.trans_le ha) hK.le,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right he hd.le
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mp ha)
    (mul_pos hθ hs).le
  rw [← mul_div_assoc, div_le_iff₀ hs]
  apply le_of_mul_le_mul_right _ (mul_pos hK hl)
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window
end
