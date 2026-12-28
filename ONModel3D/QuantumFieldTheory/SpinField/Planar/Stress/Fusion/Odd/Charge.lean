module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Infinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.High

/-!
# Leading term for an odd oriented charge packet

The majority sign is always called positive. Charge one leaves a
single magnetic leg at the origin, while all larger charges have
zero coefficient in this normalization.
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
open Remote (left right place original image)
open QFTInfra.CFT

theorem reference_limit (hc : Channel ν z K Δ c) (hk : Conformal K Δ)
    (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y)
    (ha : (0 :: (A ++ B)).Nodup) (hlen : A.length = B.length+1) :
    ∃ L : ℝ, Tendsto (fun s : ℝ => (s ^ (2*Δ)) ^ B.length *
      reference (reading K c) A B s) (𝓝[>] 0) (𝓝 L) := by
  let w (l : Fin (Remote.length A B) → Fin 2) :=
    Charge.coefficient (Charge.signs (left A).length (right B).length) l *
      c ^ Remote.length A B
  let F (l : Fin (Remote.length A B) → Fin 2) :=
    Remote.weight A B Δ * K _ l (image 0 ∘ place A B)
  refine ⟨∑ l, w l * F l, (tendsto_finsetSum _ fun l _ =>
    (Remote.point_limit hk hK ha hlen l).const_mul (w l)).congr' ?_⟩
  have hh : (0 :: ([] ++ [anchor])).Nodup := by simp [Fold.anchor_ne.symm]
  filter_upwards [distinct (List.nodup_cons.mp ha).2 hh] with s hs
  have he : (left A).map (original s) = shrink s A := by
    rw [left,List.map_map]
    rfl
  have he' : (right B).map (original s) = shrink s B ++ [anchor] := by
    rw [right,List.map_append,List.map_map]
    rfl
  rw [List.append_nil] at hs
  rw [reference,← he,← he',reading_map hc _ _ _ (by rw [he,he']; exact hs),Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold w Remote.length
  rw [place]
  ring

theorem general_reference_limit (hc : Channel ν z K Δ c) (hk : Conformal K Δ)
    (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y)
    (ha : (A ++ B).Nodup) (hlen : A.length = B.length+1) :
    ∃ L : ℝ, Tendsto (fun s : ℝ => (s ^ (2*Δ)) ^ B.length *
      reference (reading K c) A B s) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨d,hd,ha'⟩ := Shift.exists_push ha
  obtain ⟨L,hL⟩ := reference_limit hc hk hK ha' (by simpa only [List.length_map] using hlen)
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := (ht.mul_const d).const_add 1
  rw [zero_mul,add_zero] at hm
  have hr : Tendsto (fun s : ℝ => s/(1+s*d)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_div] using! ht.div hm one_ne_zero,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    exact (show 0 < s/(1+s*d) by positivity)
  have hanchor : (0 :: ([] ++ [anchor])).Nodup := by simp [Fold.anchor_ne.symm]
  have hsep := distinct (List.nodup_cons.mp ha').2 hanchor
  have hlim := (hm.rpow_const (p := -(2*Δ)) (Or.inl one_ne_zero)).mul (hL.comp hr)
  rw [Real.one_rpow,one_mul] at hlim
  refine ⟨L,hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,hr.eventually hsep] with s hs h
  rw [List.append_nil] at h
  exact (Shift.identity hc hk hs hd h hlen).symm

theorem oriented_limit (hc : Channel ν z K Δ c) (hk : Conformal K Δ)
    (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y) (hΔ : 0 < Δ)
    (ha : (A ++ B).Nodup) (hlen : B.length < A.length) :
    ∃ L : ℝ, ∀ P N : List (Point 2), (0 :: (P ++ N)).Nodup →
      Tendsto (fun s : ℝ => s ^ (((A.length:ℝ) + B.length - 1) * Δ) *
        reading K c (shrink s A ++ P) (shrink s B ++ N)) (𝓝[>] 0)
        (𝓝 (L * reading K c (0::P) N)) := by
  by_cases he : A.length = B.length + 1
  · obtain ⟨L,hL⟩ := general_reference_limit hc hk hK ha he
    refine ⟨L, fun P N hs => ?_⟩
    have ht := (residual_tendsto hc hs ha he).add (hL.mul_const (reading K c (0::P) N))
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    rw [residual,mul_sub,← mul_assoc,sub_add_cancel,← Real.rpow_mul_natCast hs.le]
    rw [show 2*Δ*(B.length : ℝ) = ((A.length:ℝ) + B.length - 1) * Δ by
      rw [he]; push_cast; ring]
  refine ⟨0,fun P N hs => ?_⟩
  rw [zero_mul]
  exact high_limit hc hΔ ha hs (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
