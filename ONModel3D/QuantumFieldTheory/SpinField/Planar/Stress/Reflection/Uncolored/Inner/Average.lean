module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner.Wiring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner.Extend
import Mathlib.Tactic.FinCases

/-!
# Recovery of a wall reading across the inner cut

The table stops at the observed wall. Beyond it the unobserved free
edges are invariant under the common exterior reflection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Inner

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge MeasureTheory NonGaussian
open LayerBridge.Twist (quarter graphWeight)

variable {s b n t r : ℕ} {ω : BondState (window b s)} {C : ℝ}
    {F : (↥(box n) → Circle) → ℝ} (o : ↥(box n))

theorem vertical (ht : 0 < t) (hb : 2*t ≤ b) (hs : 4*b < s) (hn : s ≤ n)
    (hC : 0 ≤ C) (hpin : PinBound (induced betaChi o (window t n))
      (region (box n) (window b n)) (region (box n) (cubeWall (4*t+1))) C)
    (hω : ¬ TwoCrossings s (4*b+1) ω 1) (hc : Continuous F) (hp : ∀ a, 0 ≤ F a)
    (hf : ∀ z w, (∀ i ∈ region (box n) (cubeWall s), z i = w i) → F z = F w) :
    Twist.average (induced betaChi o (window t n)) (F * sample (box n) (Arm.kernel ω)) ≤
      C^2 * Twist.average (induced betaChi o (box n)) (F * sample (box n) (Arm.kernel ω)) := by
  obtain ⟨q, hq, hcom⟩ := wire hs hω
  have hw : cubeWall (4*b+1) ⊆ window b s :=
    (window_wall (by omega)).trans (window_mono _ (by omega))
  have hi := window_wall hs
  have ha := subset (by omega : t ≤ b) n
  have hd : window t n ⊆ box n := Finset.sdiff_subset
  have he := (window_mono b hn).trans ha
  have hrec := hq.record o hw hi he hd hc hp hf
  have hrec' := hrec.extend (region_mono (window_mono b hn)) (by
    intro j _
    have hj := window_mono b hn (hw (hq.boundary j.val))
    rw [mem_region, lift, index_val o (ha.trans hd hj)]
    exact hj) (by
    intro a r
    rw [inside_freeCoupling o ha hd, inside_freeCoupling o he hd]
    exact hcom.weight (by omega) hn o a r)
  have hh := hrec'.average_le (boundary t b o) (separates ht hb (by omega) o) hC hpin
  change Twist.average (induced betaChi o (window t n)) (even F * sample (box n) (Arm.kernel ω)) ≤
    C^2 * Twist.average (induced betaChi o (box n)) (even F * sample (box n) (Arm.kernel ω)) at hh
  rw [average_even o (he.trans hd) ω hc, average_even o (he.trans hd) ω hc,
    mul_left_comm (C^2)] at hh
  exact le_of_mul_le_mul_left hh zero_lt_two

theorem good (ht : 0 < t) (hb : 2*t ≤ b) (hr : 4*b < r) (hs : r < s) (hn : s ≤ n)
    (hC : 0 ≤ C) (hpin : PinBound (induced betaChi o (window t n))
      (region (box n) (window b n)) (region (box n) (cubeWall (4*t+1))) C)
    (hω : ¬ Bad r s ω) (hc : Continuous F) (hp : ∀ a, 0 ≤ F a)
    (hf : ∀ z w, (∀ i ∈ region (box n) (cubeWall s), z i = w i) → F z = F w) :
    Twist.average (induced betaChi o (window t n)) (F * sample (box n) (Arm.kernel ω)) ≤
      C^2 * Twist.average (induced betaChi o (box n)) (F * sample (box n) (Arm.kernel ω)) := by
  have h := reverse_good (by omega : 4*b+1 ≤ r) hs hω
  by_cases hv : TwoCrossings s (4*b+1) ω 1
  · have hz : ¬ TwoCrossings s (4*b+1) ω 0 := by
      intro h0
      exact h (fun i => by fin_cases i; exact h0; exact hv)
    have hf' (z w) (he : ∀ i ∈ region (box n) (cubeWall s), z i = w i) :
        (F ∘ turn) z = (F ∘ turn) w :=
      hf _ _ (fun i hi => congrArg (quarter / ·) (he i hi))
    have hh := vertical o ht hb (by omega) hn hC hpin
      (mt (twoCrossings_swap ω).mp hz) (hc.comp continuous_turn) (fun a => hp _) hf'
    have ha : window b s ⊆ box n := Finset.sdiff_subset.trans (Angle.box_le_box hn)
    rwa [average_turn o ha, average_turn o ha] at hh
  · exact vertical o ht hb (by omega) hn hC hpin hv hc hp hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Inner
end
