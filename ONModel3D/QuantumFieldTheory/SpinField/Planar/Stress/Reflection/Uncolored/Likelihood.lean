module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Spin
import Mathlib.Tactic.Ring

/-!
# Cancellation of closed transverse edges

The local Boltzmann factor times the probability of a closed edge is
an even function of its transverse product. For open edges both endpoints
reflect together. The whole internal weight times the table likelihood
is consequently invariant under the chosen cluster reflections.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Twist (graphWeight)
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds mem_internal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open NonGaussian

variable {A D Ω : Finset Site} (o : ↥Ω) {s L : ℕ} {ω : BondState A} {q : Site → Site}

theorem closed_weight (u v : ℝ) :
    probability false v * Real.exp (betaChi * (u + v)) =
      Real.exp (betaChi * (u - |v|)) := by
  change Real.exp _ * _ = _
  rw [← Real.exp_add]
  apply congrArg Real.exp
  rcases le_total 0 v with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

theorem value_horizontal (g : ↥Ω → ↥Ω) (a : ↥Ω → Circle) (r : ↥Ω → Bool) (e : LatticeBond) :
    value o (flip g r a) 0 e = value o a 0 e := by
  simp only [value, flip, coord_zero, re_reflect]

theorem value_vertical_abs (g : ↥Ω → ↥Ω) (a : ↥Ω → Circle) (r : ↥Ω → Bool) (e : LatticeBond) :
    |value o (flip g r a) 1 e| = |value o a 1 e| := by
  have hs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  simp only [value, flip, coord_one, im_reflect, abs_mul, hs, mul_one]

theorem Representatives.value_vertical (h : Representatives ω 1 s L q) (ha : A ⊆ Ω)
    (a : ↥Ω → Circle) (r : ↥Ω → Bool) (e : ↥(internalBonds A)) (he : ω 1 e = true) :
    value o (flip (lift o q) r a) 1 e.val = value o a 1 e.val := by
  have hc : connected ω 1 e.val.1 (target e.val) := Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
  obtain ⟨hx, hy⟩ := mem_internal.mp e.property
  simp only [value, flip, coord_one, im_reflect, lift_index o q (ha hx), lift_index o q (ha hy),
    h.linked _ _ hc]
  cases hb : r (WallGate.index o (q (target e.val))) <;> simp [sign]

theorem Representatives.edge_weight (h : Representatives ω 1 s L q) (ha : A ⊆ Ω)
    (a : ↥Ω → Circle) (r : ↥Ω → Bool) (e : ↥(internalBonds A)) :
    let z := flip (lift o q) r a
    probability (ω 1 e) (value o z 1 e.val) *
        Real.exp (betaChi * (value o z 0 e.val + value o z 1 e.val)) =
      probability (ω 1 e) (value o a 1 e.val) *
        Real.exp (betaChi * (value o a 0 e.val + value o a 1 e.val)) := by
  dsimp only
  rw [value_horizontal]
  cases he : ω 1 e
  · rw [closed_weight, closed_weight, value_vertical_abs]
  · rw [h.value_vertical o ha a r e he]

theorem likelihood_product (ha : A ⊆ D) (hd : D ⊆ Ω) (ω : BondState A) (a : ↥Ω → Circle) :
    sample Ω (Arm.kernel ω) a * graphWeight (first o) (last o)
        (inside (region Ω A) (first o) (last o) (XY.freeCoupling betaChi D Ω)) a =
      ∏ e : ↥(internalBonds A), probability (ω 0 e) (value o a 0 e.val) *
        (probability (ω 1 e) (value o a 1 e.val) *
          Real.exp (betaChi * (value o a 0 e.val + value o a 1 e.val))) := by
  rw [sample_kernel o (ha.trans hd), Fin.prod_univ_two, inside_product o ha hd,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by
    simp only [mul_assoc, XY.real_div, value, coord_zero, coord_one]

theorem Representatives.likelihood (h : Representatives ω 1 s L q) (ha : A ⊆ D) (hd : D ⊆ Ω)
    (a : ↥Ω → Circle) (r : ↥Ω → Bool) :
    let W := graphWeight (first o) (last o)
      (inside (region Ω A) (first o) (last o) (XY.freeCoupling betaChi D Ω))
    sample Ω (Arm.kernel ω) (flip (lift o q) r a) * W (flip (lift o q) r a) =
      sample Ω (Arm.kernel ω) a * W a := by
  intro W
  unfold W
  rw [likelihood_product o ha hd, likelihood_product o ha hd]
  refine Finset.prod_congr rfl fun e _ => ?_
  exact congrArg₂ (· * ·)
    (congrArg (probability (ω 0 e)) (value_horizontal o _ a r e.val))
    (h.edge_weight o (ha.trans hd) a r e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
