module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Leading

/-!
# The constant and the decaying part of an even word

A neutral packet leaves an ordinary product plus a crossing error.
A nonneutral even packet has charge at least two in absolute value.
For both kinds the remainder after subtracting a constant is little-o
of the first magnetic power.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open Fusion.Cartesian (coord coord_sum modes group length_group group_map group_perm
  modes_integral mode_product charged spin_limit)
open scoped Topology ComplexConjugate

variable {n m : ℕ} {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
open QFTInfra.CFT

def StationaryTerm (Δ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, Tendsto (fun s : ℝ => s^(-Δ) * (f s - L)) (𝓝[>] 0) (𝓝 0)

namespace StationaryTerm
variable {f g : ℝ → ℝ}

theorem congr (h : StationaryTerm Δ f) (he : f =ᶠ[𝓝[>] 0] g) : StationaryTerm Δ g := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [he] with s hs
  rw [hs]

theorem const_mul (h : StationaryTerm Δ f) (a : ℝ) :
    StationaryTerm Δ (fun s => a * f s) := by
  obtain ⟨L,hL⟩ := h
  have ht := hL.const_mul a
  rw [mul_zero] at ht
  exact ⟨a*L,ht.congr (fun s => by ring)⟩

theorem sum {I : Type} [Fintype I] {F : I → ℝ → ℝ} (h : ∀ i, StationaryTerm Δ (F i)) :
    StationaryTerm Δ (fun s => ∑ i, F i s) := by
  unfold StationaryTerm at h
  choose L hL using h
  have ht := tendsto_finsetSum Finset.univ fun i _ => hL i
  rw [Finset.sum_const_zero] at ht
  refine ⟨∑ i, L i,ht.congr fun s => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

theorem scale {r : ℝ} (h : StationaryTerm Δ f) (hr : 0 < r) :
    Tendsto (fun s : ℝ => s^(-Δ) * (f s - f (s*r))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L,hL⟩ := h
  have hm : Tendsto (fun s : ℝ => s*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul] using
        (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).mul_const r
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hs hr
  have ht := hL.sub ((hL.comp hm).div_const (r^(-Δ)))
  rw [zero_div, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  dsimp only [Function.comp_apply]
  rw [Real.mul_rpow hs.le hr.le]
  have hp := Real.rpow_pos_of_pos hr (-Δ)
  field_simp
  ring

end StationaryTerm

theorem even_charge_limit (hc : Channel ν z K Δ c) (hk : Conformal K Δ) (hΔ : 0 < Δ)
    {A B P N : List (Point 2)} (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup)
    (hpos : B.length ≤ A.length) (he : Even (A.length+B.length)) :
    Tendsto (fun s : ℝ => s ^ (-Δ) *
      (s ^ (((A.length:ℝ) + B.length) * Δ) * reading K c (shrink s A ++ P) (shrink s B ++ N) -
        reading K c A B * reading K c P N)) (𝓝[>] 0) (𝓝 0) := by
  rcases hpos.eq_or_lt with heq | hlt
  · refine (Neutral.tendsto hc hΔ ha hs heq.symm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    change 0 < s at hs'
    have hq : reading K c (shrink s A) (shrink s B) =
        s ^ (-((A.length:ℝ) + B.length) * Δ) * reading K c A B := by
      have hf : Shift.move s 0 = (s • ·) := by funext x; simp [Shift.move]
      simpa only [hf,shrink,Nat.cast_add] using Shift.scale hc hk ha hs' 0
    rw [Neutral.deviation,hq,sub_mul,one_mul,Real.rpow_sub hs',neg_mul,
      Real.rpow_neg hs'.le, Real.rpow_neg hs'.le]
    have hp := Real.rpow_pos_of_pos hs' (((A.length : ℝ)+B.length)*Δ)
    field_simp
  obtain ⟨k,hk⟩ := he
  rw [hc.unbalanced ha hlt.ne',zero_mul]
  refine (high_limit hc hΔ ha hs (by omega)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  change 0 < s at hs'
  rw [sub_zero,sub_mul,one_mul,sub_eq_add_neg,Real.rpow_add hs']
  ring

theorem even_charge (hc : Channel ν z K Δ c) (hk : Conformal K Δ) (hΔ : 0 < Δ)
    {A B P N : List (Point 2)} (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup)
    (hpos : B.length ≤ A.length) (he : Even (A.length+B.length)) :
    StationaryTerm Δ (fun s => s ^ (((A.length:ℝ) + B.length) * Δ) *
      reading K c (shrink s A ++ P) (shrink s B ++ N)) :=
  ⟨_,even_charge_limit hc hk hΔ ha hs hpos he⟩

theorem even_kernel (hc : Channel ν z K Δ c) (hk : Conformal K Δ) (hΔ : 0 < Δ)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) {x : Config 2 n} {y : Config 2 m}
    (he : Even n) (hi : Function.Injective x) (hj : Function.Injective (Fin.cons 0 y)) :
    StationaryTerm Δ (fun s => s ^ ((n:ℝ) * Δ) *
      K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))) := by
  let t (b : Fin n → Bool) : Bool :=
    decide ((group x b false).length ≤ (group x b true).length)
  have hpos (b) : (group x b (!(t b))).length ≤ (group x b (t b)).length := by
    by_cases h : (group x b false).length ≤ (group x b true).length
    · simpa only [t,decide_eq_true h,Bool.not_true] using h
    simpa only [t,decide_eq_false h,Bool.not_false] using (not_le.mp h).le
  let F (b : Fin n → Bool) (d : Fin m → Bool) (s : ℝ) :=
    (coeff l b * coeff k d).re *
      (s ^ ((n:ℝ)*Δ) * reading K c (shrink s (group x b (t b)) ++ group y d (t b))
        (shrink s (group x b (!(t b))) ++ group y d (!(t b))))
  have hf (b d) : StationaryTerm Δ (F b d) := by
    have hh := even_charge hc hk hΔ ((group_perm x b (t b)).nodup_iff.mp
      (List.nodup_ofFn.mpr hi)) (Cartesian.group_nodup hj d (t b))
      (hpos b) (by rw [length_group]; exact he)
    simp only [← Nat.cast_add,length_group] at hh
    exact hh.const_mul _
  have ht := StationaryTerm.sum fun b => StationaryTerm.sum (hf b)
  have cp := hc.pos
  refine (ht.const_mul ((c^(m+n))⁻¹)).congr ?_
  filter_upwards [distinct_word hi hj] with s hs
  have hh := pair_kernel hc l k hs t
  rw [← inv_mul_cancel_left₀ (pow_pos cp (m+n)).ne'
    (K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))),hh,mul_left_comm (s^_)]
  simp only [group_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  exact congrArg ((c^(m+n))⁻¹ * ·) (mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
