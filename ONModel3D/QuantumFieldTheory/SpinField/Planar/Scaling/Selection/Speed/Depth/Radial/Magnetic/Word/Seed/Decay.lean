module

import Mathlib.Tactic.Ring

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path

/-! A power of a unit in the finite stationary algebra costs only
its residue growth with arbitrarily small slack. This slack is chosen
after fixing the positive gap of the separated word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

open Filter Module Finset
open Selection.Return.Local.Band.Path (pathRate)
open Selection.Return.Local.Response (Settles)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Germ (WeakBound)
open scoped Topology

variable {m d N : ℕ} {γ u : ℝ}

theorem rate_zero (hb : 0 < (width m:ℝ)) (hu : 0 < u) (hg : u < (width m:ℝ)^γ)
    (N d : ℕ) : Tendsto (fun n => u^n * pathRate m γ N (n-d)) atTop (𝓝 0) := by
  let c := u * (width m:ℝ)^(-γ)
  have hc : 0 < c := mul_pos hu (Real.rpow_pos_of_pos hb _)
  have hc' : c < 1 := by
    rw [show c = u * (width m:ℝ)^(-γ) from rfl,Real.rpow_neg hb.le,← div_eq_mul_inv,
      div_lt_one (Real.rpow_pos_of_pos hb _)]
    exact hg
  have h := (((tendsto_pow_const_mul_const_pow_of_lt_one N hc.le hc').comp
    (tendsto_add_atTop_nat 1)).mul_const c⁻¹).mul_const (u^d)
  rw [zero_mul,zero_mul] at h
  refine (tendsto_add_atTop_iff_nat d).mp (h.congr fun n => ?_)
  rw [Function.comp_apply,pow_succ c,Nat.cast_add,Nat.cast_one,mul_assoc _ (c^n*c),
    mul_assoc (c^n),mul_inv_cancel₀ hc.ne',mul_one,pathRate,Nat.add_sub_cancel,
    pow_add u n d]
  unfold c
  rw [mul_pow]
  ring

variable {E : Type} [CommRing E] [Algebra ℝ E] [FiniteDimensional ℝ E]
    {f g : ℕ → E}

theorem weak_zero (hf : WeakBound f) (hg : Settles g 0) :
    Settles (fun n => f n * g n) 0 := by
  let b := finBasis ℝ E
  intro L
  have hs (i) : Tendsto (fun n => b.coord i (f n) * L (b i * g n)) atTop (𝓝 0) := by
    obtain ⟨C,hC⟩ := hf (b.coord i)
    have ht := (hg (L.comp (LinearMap.mulLeft ℝ (b i)))).norm.const_mul C
    simp only [map_zero,norm_zero,mul_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
  have ht := tendsto_finsetSum univ (fun i _ => hs i)
  rw [sum_const_zero] at ht
  rw [map_zero]
  refine ht.congr fun n => ?_
  dsimp only
  conv_rhs => rw [← b.sum_repr (f n),sum_mul,map_sum]
  exact sum_congr rfl fun i _ => by rw [smul_mul_assoc,map_smul]; rfl

theorem power_zero (ρ : E →ₐ[ℝ] ℝ) {M : ℕ} (hM : (RingHom.ker ρ.toRingHom)^M = ⊥)
    {z : E} (hz : 0 < ρ z) (hb : 0 < (width m:ℝ)) (hg : ρ z < (width m:ℝ)^γ)
    (h : ∀ L : Dual ℝ E, ∃ N : ℕ, ∃ H ≥ (0:ℝ), ∀ᶠ n in atTop,
      |L (f n)| ≤ H * pathRate m γ N (n-d)) :
    Settles (fun n => z^n * f n) 0 := by
  obtain ⟨u,hu,hu'⟩ := exists_between hg
  have hu₀ := hz.trans hu
  have hr : ρ (u⁻¹ • z) = ρ z / u := by rw [map_smul,smul_eq_mul,div_eq_inv_mul]
  have hw := Letter.Period.Magnetic.Short.weak_power ρ hM
    (t := u⁻¹ • z) (by rw [hr]; exact div_pos hz hu₀)
    (by rw [hr]; exact (div_lt_one hu₀).mpr hu)
  have hv : Settles (fun n => u^n • f n) 0 := by
    intro L
    obtain ⟨N,H,_,hN⟩ := h L
    have ht := (rate_zero hb hu₀ hu' N d).const_mul H
    rw [mul_zero] at ht
    rw [map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hN] with n hn
    rw [map_smul,norm_smul,Real.norm_of_nonneg (pow_pos hu₀ _).le,Real.norm_eq_abs,
      mul_left_comm H]
    exact mul_le_mul_of_nonneg_left hn (pow_pos hu₀ _).le
  have he (n : ℕ) : (u⁻¹ • z)^n * (u^n • f n) = z^n * f n := by
    rw [smul_pow,inv_pow,smul_mul_assoc,mul_smul_comm,
      inv_smul_smul₀ (pow_pos hu₀ _).ne']
  simpa only [he] using weak_zero hw hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
