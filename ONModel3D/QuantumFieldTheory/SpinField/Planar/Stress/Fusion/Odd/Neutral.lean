module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Determinant

/-!
# Empty-stack estimate for a neutral magnetic packet

After removing all internal charges, the folded reading differs from
the product by at most one crossing error. Counting negative legs
then gives a gain of two magnetic powers.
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
open Scaling.Collision.Odd (ReadyAt foldedAt price)
open Scaling.Collision.Replica.Gate (pack)

namespace Neutral

private theorem empty (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (z : UnitFn) (k : ℕ) (Γ : Gauge) (R : ℝ) (P N A B : List Site) :
    foldedAt Stack.empty ν z k Γ R P N (pack A) (pack B) =
      blend (Cloud.site ν z k) A B [] [] P N / normalAt Γ R N.length := by
  have ht (A : List Site) : tags true (pack A) = A := by
    simpa only [List.nil_append,show tags true ([] : Replica.Free.Legs) = [] from rfl]
      using Replica.Gate.tags_true_pack [] A
  have hf (A : List Site) : tags false (pack A) = [] :=
    Replica.Gate.tags_false_pack [] A
  simp only [foldedAt, Scaling.Collision.Odd.avg, Stack.read_empty hν,
    Terminal.tags_append, blend,ht,hf]

private theorem lattice (hr : Ring.Control ν z (homogeneous Δ)) (hH : 0 < H)
    {u : ℝ} (hu : 0 < u) (d : ℕ) :
    ∀ᶠ k in atTop, ∀ {P N A B : List Site}, Target k H H d P N → Close k (H/16) u A B →
      A.length = B.length → A.length + P.length ≤ d → B.length + N.length ≤ d →
      |blend (Cloud.site ν z k) A B [] [] P N -
        blend (Cloud.site ν z k) [] [] [] [] P N * Cloud.site ν z k A B| ≤
      price d 0 * factor Δ (H/16) * factor Δ u ^ (B.length-1) * factor Δ H ^ N.length := by
  obtain ⟨M,hM⟩ := Ring.exists_capacity_at hr 256 (by norm_num)
  have h := ReadyAt.empty hr hM (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (by norm_num) hH
  filter_upwards [show ∀ᶠ k in atTop, _ from Budget.neutral h d le_rfl hu]
    with k hn P N A B ht ha he hp hq
  have hf : Close k (H/16) u [] [] := ⟨hu,ha.small,by simp,by simp,by simp⟩
  have hh := hn ht (hf.gate ha) (hf.gate ha.rev) (by simpa [back] using hp)
    (by simpa [back] using hq) he
  rw [show back [] = [] from rfl,List.nil_append,List.nil_append,empty hr.free,
    show foldedAt Stack.empty ν z k (homogeneous Δ) H P N [] [] = _ from
      empty hr.free z k (homogeneous Δ) H P N [] []] at hh
  rw [div_mul_eq_mul_div, ← sub_div,abs_div,
    abs_of_pos (Scaling.Collision.Odd.normal_pos_at _ hH _),
    div_le_iff₀ (Scaling.Collision.Odd.normal_pos_at _ hH _),
    List.length_nil,pow_zero,mul_one] at hh
  exact hh

private theorem continuum (hc : Channel ν z K Δ c)
    (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup)
    (hlen : A.length = B.length) (hd : 0 < D) (hsep : ∀ x ∈ A, ∀ y ∈ B, D < dist x y) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0,
      |many (reading K c) P N A B s - value (reading K c) [] [] P N *
        reading K c (shrink s A) (shrink s B)| ≤
        C * factor Δ (s*D) ^ (B.length-1) := by
  let d := A.length + B.length + P.length + N.length + 3
  obtain ⟨H,hH,ht⟩ := ((show ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H from self_mem_nhdsWithin).and
    (Fold.eventual_target hs (d := d) (by unfold d; omega))).exists
  refine ⟨price d 0 * factor Δ (H/16) * factor Δ H ^ N.length, ?_⟩
  filter_upwards [distinct ha hs, eventual_close (by positivity : 0 < H/16) hd hsep]
    with s hi hcl
  obtain ⟨hu,_,hg⟩ := hcl
  have h₀ : (([] ++ P) ++ ([] ++ N)).Nodup := (List.nodup_cons.mp hs).2
  have hIn : (shrink s A ++ shrink s B).Nodup :=
    List.Sublist.nodup (List.Sublist.append (List.sublist_append_left _ _)
      (List.sublist_append_left _ _)) hi
  have hlim := (Fold.limit hc hi representative_limit).sub
    ((Fold.limit hc h₀ representative_limit).mul (hc.site_limit hIn representative_limit))
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [ht,hg,lattice (hc.regular.control hc.grid) hH hu d] with k h₁ h₂ h₃
  have hb := h₃ h₁ h₂ (by simpa only [sites_length] using hlen)
    (by rw [sites_length,List.length_map]; unfold d; omega)
    (by rw [sites_length,List.length_map]; unfold d; omega)
  rw [sites_length,List.length_map] at hb
  exact hb.trans_eq (by ring)

def deviation (G : Words) (Δ : ℝ) (A B : List (Point 2)) (s : ℝ)
    (P N : List (Point 2)) : ℝ :=
  s ^ (((A.length:ℝ) + B.length - 1) * Δ) *
    (G (shrink s A ++ P) (shrink s B ++ N) - G (shrink s A) (shrink s B) * G P N)

private theorem aggregate_deviation (G : Words) (Δ : ℝ) (A B : List (Point 2)) (s : ℝ)
    (P N : List (Point 2)) :
    aggregate G (deviation G Δ A B s) P N =
      2 ^ (P.length + N.length) * (s ^ (((A.length:ℝ) + B.length - 1) * Δ) *
        (many G P N A B s - G (shrink s A) (shrink s B) * value G [] [] P N)) := by
  simp only [aggregate, deviation, many, value, blend, List.nil_append]
  simp only [mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp

theorem tendsto (hc : Channel ν z K Δ c) (hΔ : 0 < Δ)
    (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup) (hlen : A.length = B.length) :
    Tendsto (fun s => deviation (reading K c) Δ A B s P N) (𝓝[>] 0) (𝓝 0) := by
  by_cases hB : B.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero (hlen.trans hB)
    obtain rfl := List.eq_nil_of_length_eq_zero hB
    simp only [deviation,shrink,List.map_nil,List.nil_append,hc.vacuum,one_mul,sub_self,mul_zero]
    exact tendsto_const_nhds
  obtain ⟨D,hD,hsep⟩ := separation ha
  refine Fold.unpack hc.vacuum (F := deviation (reading K c) Δ A B) ?_ hs
  intro X Y hXY
  obtain ⟨C,hC⟩ := continuum hc ha hXY hlen hD hsep
  let E := (2:ℝ) ^ (X.length + Y.length) * C * factor Δ D ^ (B.length-1)
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (hid.rpow_const (p := Δ) (Or.inr hΔ.le)).mul_const E
  rw [Real.zero_rpow hΔ.ne',zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hC,self_mem_nhdsWithin] with s hb hs'
  change 0 < s at hs'
  rw [mul_comm (value (reading K c) [] [] X Y)] at hb
  have hpow := Real.rpow_pos_of_pos hs' (((A.length:ℝ) + B.length - 1) * Δ)
  rw [aggregate_deviation,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hpow,
    abs_of_pos (by positivity : (0:ℝ)<2^(X.length+Y.length))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hpow.le)
    (by positivity : (0:ℝ) ≤ 2^(X.length+Y.length))).trans_eq ?_
  have he : s ^ (((A.length:ℝ)+B.length-1)*Δ) * (s^(-2*Δ))^(B.length-1) = s^Δ := by
    rw [← Real.rpow_mul_natCast hs'.le,← Real.rpow_add hs']
    congr 1
    rw [hlen, Nat.cast_sub (by omega : 1 ≤ B.length), Nat.cast_one]
    ring
  unfold E
  rw [show factor Δ (s*D) = s^(-2*Δ) * factor Δ D from Real.mul_rpow hs'.le hD.le,
    mul_pow,← he]
  ring

end Neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
