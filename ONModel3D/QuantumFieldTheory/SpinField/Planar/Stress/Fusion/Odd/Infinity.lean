module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Infinity

/-!
# One remote leg against a packet of arbitrary length

The packet avoids the inversion pole. An extra index represents the
remote leg, so the order of the charged reading need not change.
In the inverted chart only this last index moves.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling.Collision Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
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
open QFTInfra.CFT Stress.Geometry Insertion.Radial
open NonGaussian.Harmonic.Magnetic (mesh)

theorem reading_map (hc : Channel ν z K Δ c) {I : Type}
    (P N : List I) (f : I → Point 2) (hi : (P.map f ++ N.map f).Nodup) :
    reading K c (P.map f) (N.map f) =
      ∑ l, Charge.coefficient (Charge.signs P.length N.length) l *
        (c ^ (P.length + N.length) * K _ l (f ∘ Fin.append P.get N.get)) := by
  have hinj : Function.Injective (f ∘ Fin.append P.get N.get) := by
    rwa [← List.nodup_ofFn, ← List.map_ofFn, List.ofFn_fin_append, List.ofFn_get,
      List.ofFn_get,List.map_append]
  have ht : Tendsto (fun k => position (mesh k) ∘
      ((index k ∘ f) ∘ Fin.append P.get N.get)) atTop (𝓝 (f ∘ Fin.append P.get N.get)) :=
    tendsto_pi_nhds.mpr fun _ => representative_limit _
  refine tendsto_nhds_unique (hc.site_limit hi representative_limit) ?_
  simp only [List.map_map, Charge.site_expansion]
  exact tendsto_finsetSum _ fun l _ =>
    (hc.spin _ l _ hinj _ (NonGaussian.Harmonic.Magnetic.vanishing tendsto_id) _ ht).const_mul _

namespace Remote

def left (A : List (Point 2)) := A.map some
def right (B : List (Point 2)) := B.map some ++ [none]
def length (A B : List (Point 2)) := (left A).length + (right B).length
def place (A B : List (Point 2)) : Fin (length A B) → Option (Point 2) :=
  Fin.append (left A).get (right B).get

def original (s : ℝ) : Option (Point 2) → Point 2
  | some x => s • x
  | none => anchor

def image (s : ℝ) : Option (Point 2) → Point 2
  | some x => inversion x
  | none => s • inversion anchor

def weight (A B : List (Point 2)) (Δ : ℝ) : ℝ :=
  ((A ++ B).map fun x => radius (inversion x) ^ (2 * Δ)).prod *
    radius (inversion anchor) ^ (2 * Δ)

theorem list_place (A B : List (Point 2)) :
    List.ofFn (place A B) = (A ++ B).map some ++ [none] := by
  unfold place length
  rw [List.ofFn_fin_append,List.ofFn_get,List.ofFn_get,left,right,List.map_append,List.append_assoc]

theorem distinct (ha : (0 :: (A ++ B)).Nodup) :
    Function.Injective (image 0 ∘ place A B) := by
  rw [← List.nodup_ofFn,← List.map_ofFn,list_place,List.map_append,List.map_map,
    List.map_singleton,List.nodup_append_comm]
  have hm := ha.map inv_injective
  rw [List.map_cons,show inversion (0 : Point 2) = 0 by simp [inversion]] at hm
  simpa only [Function.comp_def,image,zero_smul,List.singleton_append] using hm

theorem avoids (ha : (0 :: (A ++ B)).Nodup) {s : ℝ} (hs : 0 < s) :
    ∀ i, image s (place A B i) ≠ 0 := by
  intro i
  have hmem : place A B i ∈ (A ++ B).map some ++ [none] := by
    rw [← list_place]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  rcases List.mem_append.mp hmem with hm | hm
  · obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    rw [← he]
    exact inv_ne (by rintro rfl; exact (List.nodup_cons.mp ha).1 hx)
  rw [List.mem_singleton.mp hm]
  exact smul_ne_zero hs.ne' (inv_ne Fold.anchor_ne)

theorem weight_eq (A B : List (Point 2)) (Δ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∏ i, radius (image s (place A B i)) ^ (2 * Δ)) = s ^ (2 * Δ) * weight A B Δ := by
  let f := fun x => radius (image s x) ^ (2 * Δ)
  change (∏ i, (f ∘ place A B) i) = _
  rw [← List.prod_ofFn,← List.map_ofFn,list_place,List.map_append,List.prod_append,
    List.map_map,List.map_singleton,List.prod_singleton]
  have hp : 0 ≤ radius (inversion anchor) := Real.sqrt_nonneg _
  simp only [Function.comp_def,f,image,radius_smul hs.le,Real.mul_rpow hs.le hp,weight]
  ring

theorem identity (hk : Conformal K Δ) (ha : (0 :: (A ++ B)).Nodup)
    (l : Fin (length A B) → Fin 2) {s : ℝ} (hs : 0 < s)
    (hi : Function.Injective (image s ∘ place A B)) :
    s ^ (((length A B : ℕ) : ℝ) * Δ - 2 * Δ) * K _ l (original s ∘ place A B) =
      weight A B Δ * K _ l (image s ∘ place A B) := by
  let y := image s ∘ place A B
  have hinv := (hk _ l y hi).2 (avoids ha hs)
  change K _ l (inversion ∘ y) = (∏ j, radius (image s (place A B j)) ^ (2 * Δ)) * K _ l y at hinv
  have hd := (hk _ l _ (Insertion.Radial.inv_injective.comp hi)).1 1 0 s (by simp) hs
  have he : (fun i => s • (1 : Tensor).mulVec (inversion (y i)) + 0) =
      original s ∘ place A B := by
    funext i
    simp only [y, Function.comp_apply]
    cases place A B i <;> simp [image,original,inv_twice,Infinity.inversion_smul hs,hs.ne']
  change K _ l (fun i => s • (1 : Tensor).mulVec (inversion (y i)) + 0) =
    s ^ (-((length A B : ℕ) : ℝ) * Δ) * K _ l (inversion ∘ y) at hd
  rw [he,hinv,weight_eq _ _ _ hs] at hd
  rw [hd,← mul_assoc,← mul_assoc,← mul_assoc,← Real.rpow_add hs,← Real.rpow_add hs,
    show (length A B : ℝ) * Δ - 2 * Δ + -(length A B : ℝ) * Δ + 2 * Δ = 0 by ring,
    Real.rpow_zero,one_mul]

theorem point_limit (hk : Conformal K Δ)
    (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y)
    (ha : (0 :: (A ++ B)).Nodup) (hlen : A.length = B.length+1)
    (l : Fin (length A B) → Fin 2) :
    Tendsto (fun s : ℝ => (s ^ (2*Δ)) ^ B.length * K _ l (original s ∘ place A B))
      (𝓝[>] 0) (𝓝 (weight A B Δ * K _ l (image 0 ∘ place A B))) := by
  have hi := distinct ha
  have ht : Tendsto (fun s => image s ∘ place A B) (𝓝[>] 0) (𝓝 (image 0 ∘ place A B)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp only [Function.comp_apply]
    cases place A B i
    · simpa only [image,zero_smul] using Fold.scale_zero (inversion anchor)
    · exact tendsto_const_nhds
  have hi' := ht.eventually ((Fixed.Construction.isOpen_injective_config _).mem_nhds hi)
  refine (((hK _ l _ hi).tendsto.comp ht).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin,hi'] with s hs hs'
  change 0 < s at hs
  rw [← Real.rpow_mul_natCast hs.le, show 2 * Δ * (B.length : ℝ) =
    (length A B : ℝ) * Δ - 2 * Δ by
      simp only [length,left,right,List.length_append,List.length_map,List.length_singleton,hlen]
      push_cast
      ring]
  exact (identity hk ha l hs hs').symm

end Remote

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
