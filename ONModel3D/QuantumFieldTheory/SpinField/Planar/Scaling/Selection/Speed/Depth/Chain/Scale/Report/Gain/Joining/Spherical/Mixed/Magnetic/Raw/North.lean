module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.North
import Mathlib.Tactic.Ring

/-! Read the north-chart identity directly from the two
scalar primary laws on distinct configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel)
open Atlas (chart unit unit_pos change openDomain north north_norm)
open UniqueCFT.Kelvin (inv inv_inv)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ} {n : ℕ}
    {x : Fin n → Point 2} {z w : Atlas.Space}

theorem similarity (h : Critical.Interaction.Conformal K δ)
    (l : Fin n → Fin 2) (hx : Function.Injective x)
    (b : Point 2) {r : ℝ} (hr : 0 < r) :
    K n l (fun i => r • x i + b) = (r^(-δ))^n * K n l x := by
  have hu := (h n l x hx).1 1 b r (by simp) hr
  simp only [Matrix.one_mulVec] at hu
  rw [← Real.rpow_mul_natCast hr.le,neg_mul,mul_comm δ,← neg_mul]
  exact hu

theorem translate (h : Critical.Interaction.Conformal K δ)
    (l : Fin n → Fin 2) (hx : Function.Injective x) (b : Point 2) :
    K n l (fun i => x i + b) = K n l x := by
  simpa only [one_smul,Real.one_rpow,one_pow,one_mul] using similarity h l hx b one_pos

theorem invert (h : Critical.Interaction.Conformal K δ)
    (l : Fin n → Fin 2) (hx : Function.Injective x) (hh : ∀ i, x i ≠ 0) :
    K n l (inv ∘ x) = (∏ i, Atlas.factorAt (x i)^(-δ)) * K n l x := by
  have hu := (h n l x hx).2 hh
  change K n l (inv ∘ x) =
    (∏ i, QFTInfra.Foundation.radius (x i)^(2*δ)) * K n l x at hu
  refine hu.trans (congrArg (· * K n l x) (prod_congr rfl fun i _ => ?_))
  have hp := (Stress.Geometry.radius_pos (hh i)).le
  rw [Atlas.factorAt,Real.inv_rpow (sq_nonneg _),← Real.rpow_neg (sq_nonneg _),neg_neg,
    Real.rpow_mul hp,Real.rpow_two]

theorem pole (h : Critical.Interaction.Conformal K δ)
    (l : Fin n → Fin 2) (hz : ‖z‖ = 1) (hn : z ≠ north)
    (hx : Function.Injective x) (hh : ∀ i, x i ∈ openDomain z north) :
    K n l (change z north ∘ x) = (∏ i, Atlas.quotient z (x i)^(-δ)) * K n l x := by
  let y := fun i => x i + -Atlas.pole z
  have hy : Function.Injective y := fun i j he => hx (add_right_cancel he)
  have ht : ∀ i, y i ≠ 0 := fun i =>
    sub_ne_zero.mpr (Atlas.pole_avoid hz hn (hh i))
  have hv : Function.Injective (inv ∘ y) := (show Function.LeftInverse inv inv from inv_inv).injective.comp hy
  have he : change z north ∘ x = fun i => Atlas.modulus z • (inv ∘ y) i + Atlas.pole z :=
    funext fun i => Atlas.pole_change hz hn (hh i)
  rw [he,similarity h l hv _ (Atlas.modulus_pos z),invert h l hy ht,
    show K n l y = K n l x from translate h l hx _,← mul_assoc]
  refine congrArg (· * K n l x) ?_
  have hs (i) : Atlas.quotient z (x i)^(-δ) =
      Atlas.modulus z^(-δ) * Atlas.factorAt (y i)^(-δ) := by
    rw [← Atlas.quotient_eq hz hn (hh i),Real.mul_rpow (Atlas.modulus_pos z).le
      (Atlas.factorAt_pos (sub_ne_zero.mpr (Atlas.pole_avoid hz hn (hh i)))).le]
    rfl
  simp only [hs,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem north_eq (h : Critical.Interaction.Conformal K δ)
    (l : Fin n → Fin 2) (hz : ‖z‖ = 1)
    (hx : Function.Injective x) (hh : ∀ i, x i ∈ openDomain z north) :
    sphere K δ l (change z north ∘ x) = sphere K δ l x := by
  by_cases hn : z = north
  · rw [hn,show change north north ∘ x = x from funext fun _ => Atlas.coord_chart _ _]
  rw [sphere,sphere,pole h l hz hn hx hh,← mul_assoc,← prod_mul_distrib]
  refine congrArg (· * K n l x) (prod_congr rfl fun i _ => ?_)
  rw [← Real.mul_rpow (unit_pos _).le (Atlas.quotient_pos _ _).le,Function.comp_apply,
    Atlas.quotient,mul_div_cancel₀ _ (unit_pos _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
