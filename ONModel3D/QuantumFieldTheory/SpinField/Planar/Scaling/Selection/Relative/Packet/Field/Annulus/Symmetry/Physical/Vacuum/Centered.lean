module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Product

/-! Keep the exact constant of the two-crossing estimate when
converting the signed expansion back into a magnetic moment.
The error is small at every exponent below the endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped RealInnerProductSpace Topology Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

open Stress.Fusion.Cartesian (group group_map group_perm group_nodup length_group)
open Stress.Fusion.Odd (coeff distinct_word)
open Stress.Insertion.Radial
variable (h : Sample ν K)
variable (hg : Thermal.Dose.Leg.Geometry K Δ) (hΔ : 0 < Δ) {p : ℝ}

include h hg hΔ

theorem error (hp : p < 2*Δ)
    (ha : (A ++ B).Nodup) (ho : (0 :: (P ++ N)).Nodup) (hn : A.length ≤ B.length)
    (he : Even (A.length+B.length)) :
    Tendsto (fun t : ℝ => t^(-p) *
      (t^(((A.length:ℝ)+B.length)*Δ) * reading K 1 (shrink t A ++ P) (shrink t B ++ N) -
        reading K 1 A B * reading K 1 P N)) (𝓝[>] 0) (𝓝 0) := by
  have hk := conformal_spin hg.conformal
  have heq : spin (magneticExtension K) = K := funext fun m => funext (magneticExtension_spin _ m)
  rw [heq] at hk
  obtain ⟨D,hD⟩ := h.deviation hk hg.pair hΔ ha ho hn he
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he' := sub_pos.mpr hp
  have hl := (ht.rpow_const (Or.inr he'.le)).const_mul D
  rw [Real.zero_rpow he'.ne',mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [hD,self_mem_nhdsWithin] with t hD ht
  change 0 < t at ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _)]
  refine (mul_le_mul_of_nonneg_left hD (Real.rpow_pos_of_pos ht _).le).trans_eq ?_
  rw [sub_eq_add_neg,two_mul,Real.rpow_add ht,Real.rpow_add ht,sq]
  ring

theorem centered (hp : p < 2*Δ) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    {x : Config 2 n} {y : Config 2 m}
    (he : Even n) (hi : Function.Injective x) (hj : Function.Injective (Fin.cons 0 y)) :
    Tendsto (fun t : ℝ => t^(-p) * (t^((n:ℝ)*Δ) *
      K (m+n) (Fin.append k l) (Fin.append y ((t • ·) ∘ x)) - K n l x * K m k y))
      (𝓝[>] 0) (𝓝 0) := by
  let u (b : Fin n → Bool) : Bool :=
    decide ((group x b true).length ≤ (group x b false).length)
  have hu (b) : (group x b (u b)).length ≤ (group x b (!(u b))).length := by
    by_cases h : (group x b true).length ≤ (group x b false).length
    · simpa only [u,decide_eq_true h,Bool.not_true] using h
    simpa only [u,decide_eq_false h,Bool.not_false] using (not_le.mp h).le
  have hl (b d) := (error h hg hΔ hp
    ((group_perm x b (u b)).nodup_iff.mp (List.nodup_ofFn.mpr hi)) (group_nodup hj d (u b))
    (hu b) (by rw [length_group]; exact he)).const_mul (coeff l b * coeff k d).re
  have ht := tendsto_finsetSum Finset.univ fun b _ =>
    tendsto_finsetSum Finset.univ fun d _ => hl b d
  simp only [← Nat.cast_add,length_group,mul_zero,Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [distinct_word hi hj] with t ht
  rw [h.reconstruct l k ht u,← factor h l k hi (Fin.cons_injective_iff.mp hj).2 u]
  simp only [group_map,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  unfold Fusion.Odd.shrink
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum
end
