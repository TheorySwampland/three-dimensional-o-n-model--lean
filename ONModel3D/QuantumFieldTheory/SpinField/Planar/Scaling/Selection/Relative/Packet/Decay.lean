module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A summable time bound for all polynomial layer weights follows
from the moment decay before localization and the spatial estimate
on the undifferentiated block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory Filter
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Meet.Reading.Orbit renaming weight → layerWeight
open LocalTest (regular)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {P : Module.End ℝ (regular hk)} {S : Set (regular hk)}

theorem Decays.costs (h : Decays P S) (hs : SpatialTail P) : Costs P S := by
  intro k p hp
  obtain ⟨a,C,ρ,hC,hρ,hv,ht⟩ := h (2*p) (by omega)
  obtain ⟨H,r,D,B,hr,hu,hD,hB,hw⟩ := hs
  obtain ⟨L,s,hs,hs',hL⟩ := slope hD hr hu hρ (by omega : 1 ≤ p)
  let Z := ∑' j, layerWeight (k+1) j * s^j
  let G := layerWeight (k+1) H * layerWeight (k+1) L + Z
  have hZ : 0 ≤ Z := Orbit.sum_nonneg hs k
  have hg (k n) := zero_le_one.trans (weight_one k n)
  have hG : 0 ≤ G := add_nonneg (mul_nonneg (hg ..) (hg ..)) hZ
  let c (t : ℕ) := (G * (2*C+B)) * (layerWeight (k+1) t * ρ^t)
  refine ⟨3*(k+1)+a,c,(weight_sum _ hρ hv).mul_left _,fun t => ?_,?_⟩
  · exact mul_nonneg (mul_nonneg hG (by positivity)) (mul_nonneg (hg ..) (pow_nonneg hρ.le _))
  intro t n x hx hn
  let X := layerWeight a n * lpNorm x.val (↑(2*p : ℕ)) q.toMeasure
  have hX : ‖x.val‖ ≤ X :=
    (two_le (by omega) (LocalTest.regular_moment x (2*p))).trans
      (le_mul_of_one_le_left lpNorm_nonneg (weight_one ..))
  have hX' := (norm_nonneg _).trans hX
  let M := (2*C+B) * ρ^t * X
  have hM : 0 ≤ M := by unfold M; positivity
  have hm : 2 * lpNorm ((P^t) x).val (↑(2*p : ℕ)) q.toMeasure ≤ M := by
    refine (mul_le_mul_of_nonneg_left (ht t n x hx hn) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    change 2 * (C * ρ^t * X) ≤ (2*C+B) * ρ^t * X
    rw [← mul_assoc,← mul_assoc (2:ℝ) C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (pow_nonneg hρ.le _)) hX'
  have hl (j) (hj : cutoff H n + L*t < j) :
      ‖(source hk).slice cubes j ((P^t) x).val‖ ≤ ((j+1:ℝ)*s^j)^p * M := by
    refine (hw t n x hn j (by omega)).trans ?_
    calc
      _ = (D^t * ((j+1:ℝ)*r^j)) * (B*‖x.val‖) := by ring
      _ ≤ (((j+1:ℝ)*s^j)^p * ρ^t) * ((2*C+B)*X) := by
        exact mul_le_mul (hL t j (by omega))
          (mul_le_mul (le_add_of_nonneg_left (by positivity)) hX
            (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by unfold M; ring
  refine (late_cost hp hs hs' hM hm hl k).trans ?_
  refine (mul_le_mul_of_nonneg_right (shifted_radius hZ H L k n t) hM).trans_eq ?_
  unfold M X c G
  simp only [layerWeight,pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
