module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Density
import Mathlib.Tactic

/-! The polynomial action including the external field is steady under
local flips. Its rotation drift separates into the height and the coordinate gains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside ev_add ev_mul ev_X continuous_ev evC evC_apply visible_pderiv mem_outside rot rot_visible)
open FixedCenter.Large.Sign (Steady hiddenPoly ev_hiddenPoly loadPoly ev_loadPoly energy load
  hidden toggle toggle_hidden energy_toggle_le blind_ev rot_loadPoly rot_hiddenPoly
  height gain grad grad_visible)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {V ψ : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ}

theorem load_toggle (c : I → ℝ) (i : I) (σ : I → Spin N) :
    load c (hidden a σ) - load c (hidden a (toggle a i σ)) = 2 * c i * (σ i).val a := by
  rw [load, load, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [FixedCenter.Large.Sign.hidden, toggle_hidden, ite_true]
    ring
  · intro j _ hj
    simp only [FixedCenter.Large.Sign.hidden, toggle_hidden, ite_eq_right hj, sub_self]
  · simp

theorem steady_action (A : I → I → ℝ) (c : I → ℝ) (hV : V ∈ visible I a a) :
    ∃ s, Steady a (hiddenPoly a A + loadPoly a c + V) s := by
  let S : Poly I N := hiddenPoly a A + loadPoly a c + V
  let B := ∑ l, ∑ m, |A l m|
  let L := ∑ i, |c i|
  have hB : 0 ≤ B := by positivity
  have hL : 0 ≤ L := by positivity
  refine ⟨1 + ‖evC S‖ + B + L, by linarith only [hB, hL, norm_nonneg (evC S)],
    fun σ => ?_, fun i σ => ?_⟩
  · have := (evC S).norm_coe_le_norm σ
    rw [Real.norm_eq_abs, evC_apply] at this
    linarith only [this, hB, hL]
  · have h1 : ev V (toggle a i σ) = ev V σ := blind_ev hV _ σ
    simp only [ev_add, ev_hiddenPoly, ev_loadPoly, h1, add_sub_add_right_eq_sub]
    rw [add_sub_add_comm, load_toggle]
    refine (abs_add_le _ _).trans ((add_le_add (energy_toggle_le A i σ) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_two, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hi : |c i| ≤ L := Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith only [hi, norm_nonneg (evC S)]

theorem drift_action (hs : ∀ i j, A i j = A j i) (hV : V ∈ visible I a a)
    (hψ : ψ ∈ visible I a a) : drift a (hiddenPoly a A + loadPoly a c + V) ψ =
      height a c (grad ψ) - ∑ j, X (j, a) * gain a A V (grad ψ) j := by
  let w := grad ψ
  have h1 (i : I) (k : Fin N) (hk : k ∈ outside a a) :
      rot a k (Pi.single i 1) (pderiv (i, k) ψ) +
        pderiv (i, k) ψ * rot a k (Pi.single i 1) (hiddenPoly a A + loadPoly a c + V) =
      -(C (c i) * (X (i, k) * w i k)) +
        (X (i, a) * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) V)) -
          (loadPoly a (A i) * (X (i, k) * w i k)) := by
    have hk' := (mem_outside.mp hk).1
    have hw : rot a k (Pi.single i 1) (w i k) = X (i, a) * pderiv (i, k) (w i k) :=
      rot_visible hk'.symm i (grad_visible hψ i k i).1
    change rot a k (Pi.single i 1) (w i k) +
      w i k * rot a k (Pi.single i 1) (hiddenPoly a A + loadPoly a c + V) = _
    rw [map_add, map_add, hw, rot_loadPoly i hk', rot_hiddenPoly hs i hk',
      rot_visible hk'.symm i (hV i).1]
    ring
  have h2 : ∑ j, X (j, a) * gain a A V w j =
      ∑ i, ∑ k ∈ outside a a, X (i, a) * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) V) -
        ∑ i, ∑ k ∈ outside a a, loadPoly a (A i) * (X (i, k) * w i k) := by
    simp only [FixedCenter.Large.Sign.gain, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    refine congrArg _ ?_
    have e (j : I) : X (j, a) * ∑ m, C (A j m) * ∑ l ∈ outside a a, X (m, l) * w m l =
        ∑ m, X (j, a) * (C (A j m) * ∑ l ∈ outside a a, X (m, l) * w m l) := Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [loadPoly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hs i j]; ring
  change _ = height a c w - ∑ j, X (j, a) * gain a A V w j
  rw [h2, drift, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => h1 i k hk, height]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
