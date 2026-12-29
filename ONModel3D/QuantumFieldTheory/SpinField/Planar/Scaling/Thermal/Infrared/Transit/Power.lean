module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Packet.Link
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.High

/-! The negative internal legs pay for every short edge. This
bound uses the active temperature of each row, including in all
remaining positive and negative factors of the word. -/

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

open Stress.Fusion.Odd (shrink sites sites_length distinct separation eventual_close far)
open Collision.Odd (Target)
open Collision.Ring (factor_pos)

variable {ν : Path} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {A B P N P' N' : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν z K Δ c u)

include h in
private theorem cross {H t : ℝ} (hH : 0 < H) (ht : 0 < t) (htH : t ≤ H) (d : ℕ) :
    ∀ᶠ k in map u atTop, ∀ {p q a b : List Site},
      Target k H H d p q → Stress.Fusion.Odd.Close k H t a b →
      |Cloud.site (ν k) z k (a ++ p) (b ++ q)| ≤ ((a.length + p.length).factorial : ℝ) *
        ((256 * factor Δ t)^b.length * (256 * factor Δ H)^q.length) := by
  filter_upwards [Packet.separated_link h.control ht,Packet.separated_link h.control hH]
    with k hx hy p q a b hh hd
  have he (j) (hj : j ∈ b) (hj' : j ∈ q) : False := by
    have hz := far hH (hd.minus j hj) (hh.right j hj')
    rw [dist_self] at hz
    linarith only [hz,hH]
  let f (j : Site) := if j ∈ q then 256 * factor Δ H else 256 * factor Δ t
  have hf : 0 ≤ f := fun j => by
    unfold f
    split
    · exact mul_nonneg (by norm_num) (factor_pos _ hH).le
    exact mul_nonneg (by norm_num) (factor_pos _ ht).le
  have hb : b.map f = b.map (fun _ => 256 * factor Δ t) :=
    List.map_congr_left fun j hj => ite_eq_right (he j hj)
  have hq : q.map f = q.map (fun _ => 256 * factor Δ H) :=
    List.map_congr_left fun j hj => ite_eq_left hj
  rw [abs_of_nonneg (Length.Return.Odd.site_nonneg (h.control.free k) ..)]
  refine (Packet.weighted (h.control.free k) z k (a ++ p) (b ++ q) (fun _ => 1) f
    (fun _ => zero_le_one) hf ?_).trans_eq ?_
  swap
  · simp only [List.map_append,hb,hq,List.prod_append,List.map_const',List.prod_replicate,
      one_pow,mul_one,List.length_append]
  intro i hi j hj
  rw [one_mul]
  rcases List.mem_append.mp hj with hj | hj
  · rw [show f j = 256 * factor Δ t from ite_eq_right (he j hj)]
    apply (le_abs_self _).trans
    apply hx i j
    rcases List.mem_append.mp hi with hi|hi
    · exact hd.cross i hi j hj
    rw [dist_comm]
    exact (div_le_div_of_nonneg_right htH (by norm_num : (0:ℝ) ≤ 4)).trans
      (far hH (hd.minus j hj) (hh.left i hi))
  rw [show f j = 256 * factor Δ H from ite_eq_left hj]
  refine (le_abs_self _).trans (hy i j ?_)
  rcases List.mem_append.mp hi with hi|hi
  · exact far hH (hd.plus i hi) (hh.right j hj)
  exact hh.plain i hi j hj

include h in
theorem bound (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup) :
    ∃ C > (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      |s ^ (2 * Δ * B.length) * reading K c (shrink s A ++ P) (shrink s B ++ N)| ≤ C := by
  obtain ⟨D,hD,hsep⟩ := separation ha
  let d := P.length + N.length + 3
  obtain ⟨H,hH,ht⟩ := ((show ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H from self_mem_nhdsWithin).and
    (Fold.eventual_target hs (d := d) le_rfl)).exists
  let C := ((A.length + P.length).factorial : ℝ) *
    ((256 * factor Δ D)^B.length * (256 * factor Δ H)^N.length)
  have hC : 0 < C := by
    have hn := Nat.factorial_pos (A.length + P.length)
    have hd := factor_pos Δ hD
    have hh := factor_pos Δ hH
    unfold C
    positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,distinct ha hs,eventual_close hH hD hsep] with s hp hi hc
  change 0 < s at hp
  obtain ⟨hu,hu',hg⟩ := hc
  have hb : |reading K c (shrink s A ++ P) (shrink s B ++ N)| ≤
      ((A.length + P.length).factorial : ℝ) *
        ((256 * factor Δ (s * D))^B.length * (256 * factor Δ H)^N.length) := by
    refine le_of_tendsto (h.site hi).abs ?_
    filter_upwards [ht.filter_mono h.late,hg.filter_mono h.late,h.cross hH hu hu' d]
      with k ht' hg' hb'
    have hh := hb' ht' hg'
    rw [sites_length,sites_length,List.length_map,List.length_map] at hh
    simpa only [List.map_append,sites] using hh
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),Real.rpow_mul_natCast hp.le]
  refine (mul_le_mul_of_nonneg_left hb (pow_pos (Real.rpow_pos_of_pos hp _) _).le).trans_eq ?_
  have he : factor Δ (s * D) = (s ^ (2 * Δ))⁻¹ * factor Δ D := by
    rw [factor,Real.mul_rpow hp.le hD.le,factor,neg_mul,Real.rpow_neg hp.le]
  simp only [C,he,mul_pow,inv_pow]
  field_simp

include h in
theorem higher (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup) {e : ℝ}
    (he : 2 * Δ * B.length < e) :
    Tendsto (fun s : ℝ => s ^ e * reading K c (shrink s A ++ P) (shrink s B ++ N))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := h.bound ha hs
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := sub_pos.mpr he
  have hu := (ht.rpow_const (Or.inr hp.le)).mul_const C
  rw [Real.zero_rpow hp.ne',zero_mul] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hb,self_mem_nhdsWithin] with s hh hs'
  change 0 < s at hs'
  have hid : s ^ e = s ^ (e - 2 * Δ * B.length) * s ^ (2 * Δ * B.length) := by
    rw [← Real.rpow_add hs',sub_add_cancel]
  rw [Real.norm_eq_abs,hid,mul_assoc,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hs' _)]
  exact mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos hs' _).le

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
