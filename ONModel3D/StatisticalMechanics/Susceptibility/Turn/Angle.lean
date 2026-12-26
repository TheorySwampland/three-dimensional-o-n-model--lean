module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Expansion
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Tilt

/-! Moving a gradient from the bonds to the field legs. This is the finite angle
identity in gap (6), with the orthogonal background left in the action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open LeeYang
open LayerBridge.Capacity (Changes variation mean_sub changes_transverse)
open ExternalField.Decay (changes_graphAction continuous_coord mean_combine torque)
open FixedCenter.Large.Cylinder (inner_generator generator_inner)
open Stiffness.Slab (profile mean_double)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) (f φ : V → ℝ)

omit [DecidableEq V] in
/-- Test the first variation with the sum of current and torque. The mixed
terms cancel and leave a difference of two squares. -/
theorem variation_swap {a p : Fin N} {r : V → ℝ} {H B R T U : (V → Spin N) → ℝ}
    (hH : Continuous H) (hB : Continuous B) (hR : Continuous R)
    (hT : Continuous T) (hU : Continuous U)
    (hd : Changes a p r H (fun σ => -B σ + T σ))
    (hb : Changes a p r B R) (ht : Changes a p r T (fun σ => -U σ)) :
    mean H (fun σ => R σ - B σ ^ 2) = mean H U - mean H (fun σ => T σ ^ 2) := by
  have hc : Changes a p r (fun σ => B σ + T σ) (fun σ => R σ - U σ) := by
    intro t σ
    simpa only [sub_eq_add_neg] using (hb t σ).fun_add (ht t σ)
  have h := variation hH (hB.neg.add hT) (hB.add hT) (hR.sub hU) hd hc
  change mean H (fun σ => R σ - U σ) = -mean H (fun σ => (B σ + T σ) * (-B σ + T σ)) at h
  have he : (fun σ => (B σ + T σ) * (-B σ + T σ)) = fun σ => T σ ^ 2 - B σ ^ 2 :=
    funext fun σ => by ring
  have hB2 : Continuous (fun σ => B σ ^ 2) := hB.pow 2
  have hT2 : Continuous (fun σ => T σ ^ 2) := hT.pow 2
  rw [mean_sub _ hR hU hH, he, mean_sub _ hT2 hB2 hH] at h
  rw [mean_sub _ hR hB2 hH]
  linarith only [h]

theorem P_grad {p : Fin N} (hp : p ≠ A.j) {g : V → ℝ}
    (hg : ∀ x, (A.w + profile A.i f) x p = g x) :
    P A f p A.j (grad A φ) =
      mean (A.action f) (projection (fun x => φ x * (φ x * g x)) p) -
      mean (A.action f) (fun σ => projection (fun x => φ x * g x) A.j σ ^ 2) := by
  let B := LayerBridge.Capacity.current A.u A.v A.J A.j p φ
  let R := LayerBridge.Capacity.response A.u A.v A.J A.j p φ
  let T := projection (fun x => φ x * g x) A.j
  have he : torque A.j p (A.w + profile A.i f) 0 φ = T := by
    funext σ
    simp only [torque, T, projection, hg, Pi.zero_apply, mul_zero, zero_mul, sub_zero, mul_assoc]
  have hd : Changes A.j p φ (A.action f) (fun σ => -B σ + T σ) := by
    rw [← he]
    exact changes_graphAction hp.symm (Probe.free A f) fun _ => rfl
  have hb (σ : V → Spin N) : B σ = -flow A p A.j (grad A φ) σ := by
    simp only [B, LayerBridge.Capacity.current, inner_generator, flow, current, grad,
      FixedCenter.Large.wedge, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hr (σ : V → Spin N) :
      R σ = ∑ e, grad A φ e ^ 2 * contact A p A.j e σ := by
    simp only [R, LayerBridge.Capacity.response, generator_inner hp, grad, contact,
      FixedCenter.Large.contact]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h := variation_swap (Probe.continuous_action A f)
    (LayerBridge.Capacity.continuous_current A.u A.v A.J A.j p φ)
    (LayerBridge.Capacity.continuous_response A.u A.v A.J A.j p φ)
    (continuous_projection (fun x => φ x * g x) A.j)
    (continuous_projection (fun x => φ x * (φ x * g x)) p)
    hd (LayerBridge.Capacity.changes_current A.u A.v A.J A.j p φ)
    (changes_transverse hp.symm φ (fun x => φ x * g x))
  refine Eq.trans (congrArg (mean _) (funext fun σ => ?_)) h
  change _ = R σ - B σ ^ 2
  rw [hb, hr, neg_sq]

theorem P_transverse_grad : P A f A.k A.j (grad A φ) = 0 := by
  have hg (x : V) : (A.w + profile A.i f) x A.k = (0 : V → ℝ) x := by
    simp [profile, A.ik.symm, A.free_k]
  rw [P_grad A f φ A.jk.symm hg]
  unfold projection
  simp

/-- For a gradient, only the pair of endpoints of each open route matters. -/
theorem gap_grad : gap A f (grad A φ) =
    (1 / 2 : ℝ) * ∑ x, ∑ y, f x * f y * A.T f x y * (φ x - φ y) ^ 2 := by
  have hg (x : V) : (A.w + profile A.i f) x A.i = f x := by
    simp [profile, A.free_i]
  rw [gap, P_transverse_grad, sub_zero, P_grad A f φ A.ij hg]
  have hH := Probe.continuous_action A f
  have h1 : mean (A.action f) (projection (fun x => φ x * (φ x * f x)) A.i) =
      ∑ x, ∑ y, f x * f y * A.T f x y * (φ x) ^ 2 := by
    have h := mean_combine hH (fun x => φ x * (φ x * f x)) (fun _ => 0)
      (fun x σ => (σ x).val A.i) (fun x σ => (σ x).val A.i)
      (fun x => continuous_coord x A.i) (fun x => continuous_coord x A.i)
    simp only [zero_mul, add_zero] at h
    refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [show mean (A.action f) (fun σ => (σ x).val A.i) = A.m f x by rfl,
      Probe.ward, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : mean (A.action f) (fun σ => projection (fun x => φ x * f x) A.j σ ^ 2) =
      ∑ x, ∑ y, f x * f y * (φ x * φ y) * A.T f x y := by
    refine Eq.trans (congrArg _ (funext fun σ => ?_)) (mean_double hH
      (F := fun x y σ => (σ x).val A.j * (σ y).val A.j)
      (fun x y => (continuous_coord x A.j).mul (continuous_coord y A.j))
      fun x y => f x * f y * (φ x * φ y))
    rw [projection, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h3 : (∑ x, ∑ y, f x * f y * A.T f x y * (φ x) ^ 2) =
      ∑ x, ∑ y, f x * f y * A.T f x y * (φ y) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Probe.T_comm A f y x, mul_comm (f y)]
  rw [h1, h2, div_mul_eq_mul_div, one_mul, eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_two]
  nth_rewrite 2 [h3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
