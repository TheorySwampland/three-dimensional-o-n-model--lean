module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Infinity

/-! The one-site coefficient is determined at a fixed exterior
anchor by moving the inversion pole. Its definition uses only the
separated readings of the selected active path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation Stress.Fusion
open Collision.Ring (spinUnit factor link Stack)
open Harmonic.Spatial (index point)
open Stress.Fusion.Charge (reading representative_limit)
open Length.Return (Path Active Control)
open Bond (price)
open scoped Topology

open Stress.Fusion.Odd
open Stress.Fusion.Odd.Remote (left right place original image)
open Stress.Fusion.Fold (anchor)
open QFTInfra.CFT

variable {ν : Path} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {A B P N P' N' : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν z K Δ c u)
    (hk : Conformal K Δ) (hK : ∀ m l y, Function.Injective y → ContinuousAt (K m l) y)

include h hk hK in
private theorem remote (ha : (0 :: (A ++ B)).Nodup) (he : A.length = B.length + 1) :
    ∃ L : ℝ, Tendsto (fun s : ℝ => (s ^ (2*Δ)) ^ B.length *
      reference (reading K c) A B s) (𝓝[>] 0) (𝓝 L) := by
  let w (l : Fin (Remote.length A B) → Fin 2) :=
    Charge.coefficient (Charge.signs (left A).length (right B).length) l *
      c ^ Remote.length A B
  have hr := tendsto_finsetSum Finset.univ fun l _ =>
    (Remote.point_limit hk hK ha he l).const_mul (w l)
  refine ⟨_,hr.congr' ?_⟩
  have hh : (0 :: ([] ++ [anchor])).Nodup := by simp [Fold.anchor_ne.symm]
  filter_upwards [distinct (List.nodup_cons.mp ha).2 hh] with s hs
  have hl : (left A).map (original s) = shrink s A := by rw [left,List.map_map]; rfl
  have hm : (right B).map (original s) = shrink s B ++ [anchor] := by
    rw [right,List.map_append,List.map_map]
    rfl
  rw [List.append_nil] at hs
  rw [reference,← hl,← hm,h.mapped _ _ _ (by rw [hl,hm]; exact hs),Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold w Remote.length place
  ring

include h hk in
private theorem similarity (ha : (A ++ B).Nodup) {t : ℝ} (ht : 0 < t) (v : Point 2) :
    reading K c (A.map (Shift.move t v)) (B.map (Shift.move t v)) =
      t ^ (-((A.length + B.length : ℕ) : ℝ) * Δ) * reading K c A B := by
  have hi : Function.Injective (Fin.append A.get B.get) := by
    rwa [← List.nodup_ofFn,List.ofFn_fin_append,List.ofFn_get,List.ofFn_get]
  rw [h.mapped _ _ _ (by rw [← List.map_append]; exact ha.map (Shift.injective ht v)),
    reading,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he := (hk _ l _ hi).1 1 v t (by simp) ht
  have hm : (fun i => t • (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (Fin.append A.get B.get i) + v) =
      Shift.move t v ∘ Fin.append A.get B.get := by
    funext i
    simp [Shift.move]
  rw [hm] at he
  rw [he]
  ring

include h hk hK in
theorem anchor_limit (ha : (A ++ B).Nodup) (he : A.length = B.length + 1) :
    ∃ L : ℝ, Tendsto (fun s : ℝ => (s ^ (2*Δ)) ^ B.length *
      reference (reading K c) A B s) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨d,hd,hdist⟩ := Shift.exists_push ha
  obtain ⟨L,hL⟩ := h.remote hk hK hdist (by simpa only [List.length_map] using he)
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let r (s : ℝ) := 1+s*d
  have hr : Tendsto r (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul,add_zero] using (ht.mul_const d).const_add 1
  have hs : Tendsto (fun s : ℝ => s/r s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_div] using! ht.div hr one_ne_zero,?_⟩
    filter_upwards [self_mem_nhdsWithin,hr.eventually (lt_mem_nhds one_pos)] with s hp hp'
    exact div_pos hp hp'
  have hlim := (hr.rpow_const (p := -(2*Δ)) (Or.inl one_ne_zero)).mul (hL.comp hs)
  rw [Real.one_rpow,one_mul] at hlim
  refine ⟨L,hlim.congr' ?_⟩
  have hh : (0 :: ([] ++ [anchor])).Nodup := by simp [Fold.anchor_ne.symm]
  filter_upwards [self_mem_nhdsWithin,hs.eventually (distinct (List.nodup_cons.mp hdist).2 hh)]
    with s hp hi
  change 0 < s at hp
  rw [List.append_nil] at hi
  let v := -(s • (d • anchor))
  have hr' : 0 < r s := by unfold r; positivity
  have hb (X : List (Point 2)) :
      (shrink (s/r s) (X.map (Shift.push d))).map (Shift.move (r s) v) = shrink s X := by
    rw [shrink,List.map_map,List.map_map,shrink]
    refine List.map_congr_left fun x _ => ?_
    change r s • ((s / r s) • (x + d • anchor)) + -(s • (d • anchor)) = s • x
    rw [smul_smul,mul_div_cancel₀ _ hr'.ne',smul_add,add_neg_cancel_right]
  have hm : Shift.move (r s) v anchor = anchor := by
    simp [Shift.move,r,v,add_smul,smul_smul]
  have hu := h.similarity hk hi hr' v
  rw [List.map_append,hb,hb,List.map_singleton,hm] at hu
  simp only [shrink,List.length_append,List.length_map,List.length_singleton,he] at hu
  simp only [Function.comp_apply,List.length_map,reference,shrink]
  have hw :
      (s ^ (2*Δ)) ^ B.length * r s ^ (-((B.length + 1 + (B.length + 1) : ℕ) : ℝ) * Δ) =
        r s ^ (-(2*Δ)) * ((s/r s) ^ (2*Δ)) ^ B.length := by
    rw [Real.div_rpow hp.le hr'.le,div_pow,div_eq_mul_inv,mul_comm (r s ^ (-(2*Δ))),
      mul_assoc,← Real.rpow_mul_natCast hr'.le,← Real.rpow_neg hr'.le,← Real.rpow_add hr']
    congr 2
    push_cast
    ring
  rw [hu,← mul_assoc,← hw,mul_assoc]

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
