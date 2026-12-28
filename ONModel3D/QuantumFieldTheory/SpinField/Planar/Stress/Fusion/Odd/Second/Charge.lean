module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Even
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.High
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Neutral

/-!
# Even readings below twice the magnetic energy

Each negative leg costs a small-scale two-point factor. For a
nonneutral even packet there are at least two excess positive legs.
In a neutral packet the shell comparison saves one such factor
after subtraction of the ordinary product. Both savings work at
any exponent strictly below twice the magnetic energy.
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

namespace Second

variable {p : ℝ}

private theorem vanish {k : ℕ} {a C : ℝ} {f : ℝ → ℝ}
    (ha : 2*Δ*(k : ℝ) < a) (hD : 0 < D)
    (h : ∀ᶠ s : ℝ in 𝓝[>] 0, |f s| ≤ C * factor Δ (s*D)^k) :
    Tendsto (fun s : ℝ => s^a * f s) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hi.rpow_const (p := a-2*Δ*k)
    (Or.inr (sub_nonneg.mpr ha.le))).mul_const (C * factor Δ D ^ k)
  rw [Real.zero_rpow (sub_pos.mpr ha).ne',zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin,h] with s hs hb
  change 0 < s at hs
  have hpow := Real.rpow_pos_of_pos hs a
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hpow]
  refine (mul_le_mul_of_nonneg_left hb hpow.le).trans_eq ?_
  have he : s^a * (s^(-2*Δ))^k = s^(a-2*Δ*k) := by
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs]
    congr 1
    ring
  rw [show factor Δ (s*D) = s^(-2*Δ) * factor Δ D from Real.mul_rpow hs.le hD.le,
    mul_pow,← he]
  ring

private theorem high (hc : Channel ν z K Δ c) (hΔ : 0 < Δ) (hp : p < 2*Δ)
    (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup)
    (hlen : B.length + 1 < A.length) :
    StationaryTerm p (fun s => s ^ (((A.length:ℝ)+B.length)*Δ) *
      reading K c (shrink s A ++ P) (shrink s B ++ N)) := by
  obtain ⟨D,hD,hsep⟩ := separation ha
  let d := P.length + N.length + 3
  obtain ⟨H,hH,ht⟩ := ((show ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H from self_mem_nhdsWithin).and
    (Fold.eventual_target hs (d := d) le_rfl)).exists
  let C := ((A.length + P.length).factorial : ℝ) *
    ((256:ℝ)^B.length * (256 * factor Δ H)^N.length)
  have hpow : 2*Δ*(B.length : ℝ) < ((A.length : ℝ)+B.length)*Δ-p := by
    have hl : (B.length:ℝ)+2 ≤ A.length := by
      exact_mod_cast (show B.length+2 ≤ A.length by omega)
    linarith only [mul_le_mul_of_nonneg_right hl hΔ.le,hp]
  have hb : ∀ᶠ s : ℝ in 𝓝[>] 0,
      |reading K c (shrink s A ++ P) (shrink s B ++ N)| ≤
        C * factor Δ (s*D)^B.length := by
    filter_upwards [distinct ha hs,eventual_close hH hD hsep] with s hi hcl
    obtain ⟨hu,hu',hg⟩ := hcl
    refine le_of_tendsto (hc.site_limit hi representative_limit).abs ?_
    filter_upwards [ht,hg,lattice_bound (d := d) (hc.regular.control hc.grid) hH hu hu']
      with k ht' hg' hb'
    have hh := hb' ht' hg'
    rw [sites_length,sites_length,List.length_map,List.length_map] at hh
    simp only [List.map_append]
    exact hh.trans_eq (by unfold C; rw [mul_pow]; ring)
  refine ⟨0,(vanish hpow hD hb).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs'
  change 0 < s at hs'
  rw [sub_zero,sub_eq_add_neg,Real.rpow_add hs']
  ring

private theorem neutral (hc : Channel ν z K Δ c) (hK : Conformal K Δ)
    (hp : p < 2*Δ) (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup)
    (hlen : A.length = B.length) :
    StationaryTerm p (fun s => s ^ (((A.length:ℝ)+B.length)*Δ) *
      reading K c (shrink s A ++ P) (shrink s B ++ N)) := by
  by_cases hB : B.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero (hlen.trans hB)
    obtain rfl := List.eq_nil_of_length_eq_zero hB
    refine ⟨reading K c P N,?_⟩
    simp only [shrink,List.map_nil,List.nil_append,List.length_nil,Nat.cast_zero,
      add_zero,zero_mul,Real.rpow_zero,one_mul,sub_self,mul_zero]
    exact tendsto_const_nhds
  obtain ⟨D,hD,hsep⟩ := separation ha
  let f (s : ℝ) (X Y : List (Point 2)) :=
    s ^ (Δ-p) * Neutral.deviation (reading K c) Δ A B s X Y
  have hr : Tendsto (fun s => f s P N) (𝓝[>] 0) (𝓝 0) := by
    refine Fold.unpack hc.vacuum (F := f) ?_ hs
    intro X Y hXY
    obtain ⟨C,hC⟩ := Neutral.continuum hc ha hXY hlen hD hsep
    have hpow : 2*Δ*((B.length-1 : ℕ) : ℝ) <
        ((A.length:ℝ)+B.length)*Δ-p := by
      rw [hlen,Nat.cast_sub (by omega : 1 ≤ B.length),Nat.cast_one]
      linarith only [hp]
    have ht := (vanish hpow hD hC).const_mul (2^(X.length+Y.length))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    change 0 < s at hs'
    have hF : aggregate (reading K c) (f s) X Y = s^(Δ-p) *
        aggregate (reading K c) (Neutral.deviation (reading K c) Δ A B s) X Y := by
      simp only [aggregate,f,Finset.mul_sum,mul_assoc]
    rw [hF,Neutral.aggregate_deviation,
      show ((A.length:ℝ)+B.length)*Δ-p = (Δ-p)+((A.length:ℝ)+B.length-1)*Δ by ring,
      Real.rpow_add hs']
    ring
  refine ⟨reading K c A B * reading K c P N,hr.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs'
  change 0 < s at hs'
  have hq : reading K c (shrink s A) (shrink s B) =
      s ^ (-((A.length:ℝ) + B.length) * Δ) * reading K c A B := by
    have hf : Shift.move s 0 = (s • ·) := by funext x; simp [Shift.move]
    simpa only [hf,shrink,Nat.cast_add] using Shift.scale hc hK ha hs' 0
  dsimp only [f,Neutral.deviation]
  rw [hq, ← mul_assoc, ← Real.rpow_add hs',
    show Δ-p+((A.length:ℝ)+B.length-1)*Δ = ((A.length:ℝ)+B.length)*Δ-p by ring,
    Real.rpow_sub hs',neg_mul,Real.rpow_neg hs'.le,Real.rpow_neg hs'.le]
  have ht := Real.rpow_pos_of_pos hs' (((A.length : ℝ)+B.length)*Δ)
  field_simp

theorem charge (hc : Channel ν z K Δ c) (hK : Conformal K Δ)
    (hΔ : 0 < Δ) (hp : p < 2*Δ)
    (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup)
    (hpos : B.length ≤ A.length) (he : Even (A.length+B.length)) :
    StationaryTerm p (fun s => s ^ (((A.length:ℝ) + B.length) * Δ) *
      reading K c (shrink s A ++ P) (shrink s B ++ N)) := by
  rcases hpos.eq_or_lt with h|h
  · exact neutral hc hK hp ha hs h.symm
  obtain ⟨k,hk⟩ := he
  exact high hc hΔ hp ha hs (by omega)

end Second

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
