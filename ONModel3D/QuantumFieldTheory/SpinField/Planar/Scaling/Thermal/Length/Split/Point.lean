module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Transfer

/-! Pointwise splitting with only a record at the inner scale.
The whole-lattice estimate includes equal negative labels. Averaging
over the full pair of translated cubes therefore costs no diagonal
correction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open Filter StatisticalMechanics PhaseDiagram NonGaussian Bridge NearLeg
open Return (Active)
open Ratio.Mark (slope)

variable {D C c a : ℝ}

theorem point (hc : 0 < c) (hd : Density D c) (hC : 1 ≤ C)
    (ha : 0 < a) (A : ℝ) (B : ℕ) :
    ∃ (J : ℕ) (U : ℝ), 0 < U ∧ ∀ (β : Band) (i j : ℕ), i + J ≤ j →
      (2:ℝ)^j * m β ≤ D → let ν := XY.freeState (β:ℝ)
      Charge.Regular (Qualification.amplitude ν) (-slope) C (2^i) →
      ∀ z, ∀ e ∈ ends a A j z, ∀ u ∈ move z (box (3*(B*2^i))), ∀ v ∈ move z (box (3*(B*2^i))),
        fourPoint ν e.1 e.2 u v * relative β i ≤ U * g β j * width ν slope j := by
  obtain ⟨J,K,T,hK,hT,hout⟩ := outer hc hd (3*B+8) A slope ha
  obtain ⟨δ,L,hδ,hL,hn⟩ := neighbor hC hc hd hK hT
  obtain ⟨N,hN⟩ := volume (3*B+8) hδ
  refine ⟨J,cost K T L N,cost_pos hK hT hL N,?_⟩
  intro β i j hij hm ν hr z e he u hu v hv
  have hν : Active ν := Active.band β
  have hi := dyadic_mono (in_band β.property) (show i ≤ j by omega) hm
  have hg : 0 < g β j := hν.axial_pos _
  have hw := hν.width_pos slope j
  have ho := hout β i j hij hm z e he
  let S := move z (box ((3*B+8)*2^i))
  have hs (w) (h : w ∈ move z (box (3*(B*2^i)))) : move w (box (8*2^i)) ⊆ S := by
    intro t ht
    unfold S
    rw [Nat.add_mul,Nat.mul_assoc 3]
    exact enlarged h ht
  have hsub : move z (box (3*(B*2^i))) ⊆ S := fun w h => hs w h (by simp [mem])
  have hdiag (w) (h : w ∈ move z (box (3*(B*2^i)))) := (ho w (hsub h)).2
  refine spread β.property hK hT hL hg hw (hN z i) hsub (fun w h => (ho w h).1)
    hdiag ?_ hu hv
  intro w h
  obtain ⟨E,hE,hvol,he'⟩ := hn β i hi hr e.1 e.2 w _ _ hg hw
    (fun t ht => (ho t (hs w h ht)).1) (hdiag w h)
  exact ⟨E,hE.trans (hs w h),hvol,he'⟩

private theorem pair_average {β q U : ℝ} {z : Site} {t : ℕ} {e : Site × Site}
    (h : ∀ u ∈ move z (box (3*t)), ∀ v ∈ move z (box (3*t)),
      fourPoint (XY.freeState β) e.1 e.2 u v * q ≤ U) :
    splitPair β t z e * q ≤ U := by
  have hp : 0 < ((box (3*t)).card:ℝ) := by rw [Pressure.box_card]; positivity
  rw [splitPair,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simp only [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ box (3*t), ∑ _ ∈ box (3*t), U := by
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      exact h _ ((mem_move z u).mpr hu) _ ((mem_move z v).mpr hv)
    _ = _ := by rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]; ring

/-- The charge history is imposed only on the inner endpoint. -/
theorem atRecord (hc : 0 < c) (hd : Density D c) : AtRecord D slope := by
  intro C hC a A ha
  refine Frequently.of_forall fun B => ?_
  obtain ⟨J,U,hU,h⟩ := point hc hd hC ha A B
  refine ⟨J,U,hU,fun β hb i j hij hm hr z e he => ?_⟩
  exact pair_average (h ⟨β,hb⟩ i j hij hm hr z e he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
