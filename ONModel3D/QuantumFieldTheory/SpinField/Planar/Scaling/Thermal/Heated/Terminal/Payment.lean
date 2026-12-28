module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Order.Filter.Finite

/-! Choose the separation exponent after the price of the
elimination polynomials. The same exponent works for all arities
in the local class. Only the original uncontracted magnetic word
requires the lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Critical Heat Filter NonGaussian Set
open QFTInfra.Foundation (Config)
open Critical.Interaction (radius)
open Reheat (profile)
open scoped Topology

variable {N n : ℕ} {s c D K Δ η C δ : ℝ} {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {T : ℕ → ℝ} {t : ℝ} {P Q : FieldLaw 2}

structure Payment (x : Table N s) (P : FieldLaw 2) (Δ C K B d : ℝ) : Prop where
  positive : 0 < x.plain P x.x
  linear : 2 ≤ B * x.plain P x.x
  square : 1 ≤ B * (x.plain P x.x)^2
  price : K * (2^(2*x.n) * Component.wickCost (2*x.n) C / d ^ (Δ*(2*x.n:ℕ))) ≤ B

private theorem absorb (hc : 0 < c) (hδ : 0 < δ) (D L R : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ s : ℝ in atTop,
      2 ≤ s ^ δ * (c * (s ^ (-a)) ^ D) ∧
      1 ≤ s ^ δ * (c * (s ^ (-a)) ^ D)^2 ∧ R / (s ^ (-a)) ^ L ≤ s ^ δ := by
  have ht (v : ℝ) : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < δ + -a*v := by
    have hm : Tendsto (fun a : ℝ => δ + -a*v) (𝓝[>] 0) (𝓝 (δ + -0*v)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).neg.mul_const v).const_add δ
    exact hm.eventually_const_lt (by simpa using hδ)
  filter_upwards [ht D,ht (2*D),ht L] with a ha hb hl
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop ha).eventually_ge_atTop (2/c),
    (tendsto_rpow_atTop hb).eventually_ge_atTop (1/c^2),
    (tendsto_rpow_atTop hl).eventually_ge_atTop R] with s hs h₁ h₂ h₃
  rw [Real.rpow_add hs] at h₁ h₂ h₃
  rw [show -a * (2*D) = (-a*D)*2 by ring, Real.rpow_mul hs.le,Real.rpow_two] at h₂
  rw [← Real.rpow_mul hs.le,← Real.rpow_mul hs.le,mul_pow]
  refine ⟨?_,?_,(div_le_iff₀ (by positivity)).mpr h₃⟩
  · rw [mul_left_comm]
    exact (div_le_iff₀' hc).mp h₁
  rw [mul_left_comm]
  exact (div_le_iff₀' (sq_pos_of_pos hc)).mp h₂

theorem payment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi T m (u i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (N : ℕ) (C K Δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ s : ℝ in atTop, ∀ x : Table N s,
      (∀ j, ‖x.x j‖ ≤ N+2) → Apart x.x s a → Payment x P Δ C K (s^δ) (s^(-a)) := by
  let R := 4*((N:ℝ)+2)
  choose c D hc _ hl using fun n => Sign.lower hν hS hp h hT ht hz hg
    (show 0 < R by unfold R; positivity) n
  have hcost (n : ℕ) := absorb (hc n) hδ (D n) (Δ*(2*n:ℕ))
    (K * (2^(2*n) * Component.wickCost (2*n) C))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_all_finite (finite_Iic N)).mpr fun n _ => hcost n] with a ha hh
  filter_upwards [eventually_gt_atTop 1,(eventually_all_finite (finite_Iic N)).mpr hh]
    with s hs hpay x hx hsep
  have hsp := zero_lt_one.trans hs
  have hd : s ^ (-a) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hs.le
      (neg_nonpos.mpr (le_of_lt (show 0 < a from ha)))⟩
  have hdiam (i j) : radius (x.x i - x.x j) ≤ R := by
    refine (Collision.Ring.radius_le_two_norm _).trans ?_
    unfold R
    linarith only [hx i,hx j,norm_sub_le (x.x i) (x.x j)]
  have hlo := hl x.n x.x _ hd hsep hdiam
  obtain ⟨hp₁,hp₂,hp₃⟩ := hpay x.n x.size
  have hpos := mul_pos (hc x.n) (Real.rpow_pos_of_pos hd.1 (D x.n))
  refine ⟨hpos.trans_le hlo,hp₁.trans (mul_le_mul_of_nonneg_left hlo (by positivity)),
    hp₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hlo 2) (by positivity)),?_⟩
  rwa [← mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
