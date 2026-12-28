module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Infinity

/-!
# Avoiding a packet point at the contraction center

Shift the packet parallel to the fixed anchor. A simultaneous change
of the contraction parameter and a similarity fixing the anchor
recovers the original configuration exactly. Only a factor tending
to one survives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open Fold (Words aggregate value anchor one)
open scoped Topology

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {A B P N P' N' : List (Point 2)} {b H D : ℝ} {d : ℕ}
open QFTInfra.CFT

namespace Shift

def move (t : ℝ) (v x : Point 2) := t • x + v

theorem injective {t : ℝ} (h : 0 < t) (v : Point 2) : Function.Injective (move t v) :=
  fun _ _ e => smul_right_injective _ h.ne' (add_right_cancel e)

theorem scale (hc : Channel ν z K Δ c) (hk : Conformal K Δ)
    (ha : (A ++ B).Nodup) {t : ℝ} (h : 0 < t) (v : Point 2) :
    reading K c (A.map (move t v)) (B.map (move t v)) =
      t ^ (-((A.length + B.length : ℕ) : ℝ) * Δ) * reading K c A B := by
  have hi : Function.Injective (Fin.append A.get B.get) := by
    rwa [← List.nodup_ofFn,List.ofFn_fin_append,List.ofFn_get,List.ofFn_get]
  have ht : (A.map (move t v) ++ B.map (move t v)).Nodup := by
    rw [← List.map_append]
    exact ha.map (injective h v)
  rw [reading_map hc _ _ _ ht,reading,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd := (hk _ l _ hi).1 1 v t (by simp) h
  change K _ l (fun i => t • (1 : Tensor).mulVec (Fin.append A.get B.get i) + v) =
    t ^ (-((A.length + B.length : ℕ) : ℝ) * Δ) * K _ l (Fin.append A.get B.get) at hd
  have he : (fun i => t • (1 : Tensor).mulVec (Fin.append A.get B.get i) + v) =
      move t v ∘ Fin.append A.get B.get := by
    funext i
    simp [move]
  rw [he] at hd
  rw [hd]
  ring

def push (d : ℝ) (x : Point 2) := x + d • anchor

theorem exists_push (ha : (A ++ B).Nodup) :
    ∃ d : ℝ, 0 < d ∧ (0 :: (A.map (push d) ++ B.map (push d))).Nodup := by
  have hp : ∀ᶠ d : ℝ in atTop, ∀ x ∈ A ++ B, -(x 0) < d :=
    (eventually_all_finite (A ++ B).finite_toSet).mpr fun x _ => eventually_gt_atTop _
  obtain ⟨d,hd,hx⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨d,hd,?_⟩
  rw [← List.map_append]
  refine List.nodup_cons.mpr ⟨?_,ha.map (fun _ _ h => add_right_cancel h)⟩
  intro hh
  obtain ⟨x,hm,he⟩ := List.mem_map.mp hh
  have he' := congrFun he 0
  simp only [push,Fold.anchor,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,
    mul_one,Pi.zero_apply] at he'
  linarith only [hx x hm,he']

theorem identity (hc : Channel ν z K Δ c) (hk : Conformal K Δ)
    {s d : ℝ} (hp : 0 < s) (hd : 0 < d)
    (hs : (shrink (s / (1+s*d)) (A.map (push d)) ++
      (shrink (s / (1+s*d)) (B.map (push d)) ++ [anchor])).Nodup)
    (hlen : A.length = B.length+1) :
    (s ^ (2*Δ)) ^ B.length * reference (reading K c) A B s =
      (1+s*d)^(-(2*Δ)) * (((s/(1+s*d)) ^ (2*Δ)) ^ (B.map (push d)).length *
        reference (reading K c) (A.map (push d)) (B.map (push d)) (s/(1+s*d))) := by
  let r := 1+s*d
  let v := -(s • (d • anchor))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hb (X : List (Point 2)) :
      (shrink (s/r) (X.map (push d))).map (move r v) = shrink s X := by
    rw [shrink,List.map_map,List.map_map,shrink]
    refine List.map_congr_left fun x _ => ?_
    change r • ((s/r) • (x + d • anchor)) + -(s • (d • anchor)) = s • x
    rw [smul_smul,mul_div_cancel₀ _ hr.ne',smul_add,add_neg_cancel_right]
  have hh : move r v anchor = anchor := by
    simp [move,r,v,add_smul,smul_smul]
  have he := scale hc hk hs hr v
  rw [List.map_append,hb,hb,List.map_singleton,hh] at he
  simp only [shrink,List.length_append,List.length_map,List.length_singleton,hlen] at he
  have hw :
      (s ^ (2*Δ)) ^ B.length * r ^ (-((B.length + 1 + (B.length + 1) : ℕ) : ℝ) * Δ) =
        r ^ (-(2*Δ)) * ((s/r) ^ (2*Δ)) ^ B.length := by
    rw [Real.div_rpow hp.le hr.le,div_pow,div_eq_mul_inv,mul_comm (r ^ (-(2*Δ))),
      mul_assoc,← Real.rpow_mul_natCast hr.le,← Real.rpow_neg hr.le,← Real.rpow_add hr]
    congr 2
    push_cast
    ring
  rw [List.length_map]
  unfold reference shrink
  rw [he,← mul_assoc,hw,mul_assoc]

end Shift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
