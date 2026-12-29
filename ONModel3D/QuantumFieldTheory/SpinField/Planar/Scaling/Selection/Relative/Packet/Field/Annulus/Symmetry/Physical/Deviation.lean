module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Neutral

/-! An oriented even word differs from the product of its
two limiting marginals by at most two powers of the magnetic
scale. The row bound is passed to the limit for each fixed
positive contraction before the contraction tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped RealInnerProductSpace Topology Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν K) {t : ℝ}

include h in
theorem deviation (hk : Conformal K Δ) (hp : UnitTwoPoint K Δ) (hΔ : 0 < Δ)
    (ha : (A ++ B).Nodup) (ho : (0 :: (P ++ N)).Nodup) (hn : A.length ≤ B.length)
    (he : Even (A.length+B.length)) :
    ∃ D : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      |t^(((A.length:ℝ)+B.length)*Δ) * reading K 1 (shrink t A ++ P) (shrink t B ++ N) -
        reading K 1 A B * reading K 1 P N| ≤ D * (t^Δ)^2 := by
  obtain ⟨C,hC,hb⟩ := h.uniform hp hk ha ho
  refine ⟨Comparison.cost C A B P N,?_⟩
  filter_upwards [hb,Fusion.Odd.distinct ha ho,Fusion.Odd.Layer.eventually_unit]
    with t ht hi hu
  have hc := h.inner_limit hk ha hu.1
  have hd := h.outer_limit Δ t (List.nodup_cons.mp ho).2
  have hl := (h.limit hi).const_mul ((t^Δ)^(A.length+B.length))
  rw [← Real.rpow_mul_natCast hu.1.le,mul_comm Δ,Nat.cast_add] at hl
  apply le_of_tendsto (hl.sub (hc.mul hd) |>.abs)
  filter_upwards [ht] with k he'
  rw [← Nat.cast_add,mul_comm _ Δ,Real.rpow_mul_natCast hu.1.le,← h.joint]
  exact Comparison.bound (h.result Δ hu.1 k) (h.neutral Δ hu.1 k) hC.le
    (Real.rpow_pos_of_pos hu.1 _) (Real.rpow_le_one hu.1.le hu.2 hΔ.le)
    hn he (List.nodup_cons.mp ho).2 he'

include h in
theorem two_crossings (hk : Conformal K Δ) (hp : UnitTwoPoint K Δ) (hΔ : 0 < Δ)
    {d : ℝ} (hd : d < 2*Δ) (ha : (A ++ B).Nodup) (ho : (0 :: (P ++ N)).Nodup)
    (hn : A.length ≤ B.length) (he : Even (A.length+B.length)) :
    StationaryTerm d (fun t => t^(((A.length:ℝ)+B.length)*Δ) *
      reading K 1 (shrink t A ++ P) (shrink t B ++ N)) := by
  obtain ⟨D,hD⟩ := h.deviation hk hp hΔ ha ho hn he
  refine ⟨reading K 1 A B * reading K 1 P N,?_⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he' := sub_pos.mpr hd
  have hl := (ht.rpow_const (Or.inr he'.le)).const_mul D
  rw [Real.zero_rpow he'.ne',mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [hD,self_mem_nhdsWithin] with t hD ht
  change 0 < t at ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _)]
  refine (mul_le_mul_of_nonneg_left hD (Real.rpow_pos_of_pos ht _).le).trans_eq ?_
  rw [sub_eq_add_neg,two_mul,Real.rpow_add ht,Real.rpow_add ht,sq]
  ring

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
