module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Switch
import Mathlib.Tactic.Ring

/-! Use the magnetic primary laws for the two elementary transformations
in a stereographic change of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Atlas (chart unit unit_pos change openDomain north north_norm)
open UniqueCFT.Kelvin (inv inv_inv)
variable {K : Kernel 2} {δ : ℝ} {n : ℕ} {l : Fin n → Fin 2}
  {x : Fin n → Point 2} {z w : Atlas.Space}

theorem similarity (h : (magneticExtension K).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (hx : Function.Injective x)
    (b : Point 2) {r : ℝ} (hr : 0 < r) :
    K n l (fun i => r • x i + b) = (r^(-δ))^n * K n l x := by
  have hu := (h.primary n (.inl ∘ l) x hx).1 1 b r (by simp) hr
  change magneticExtension K n (.inl ∘ l) _ =
    r ^ (-(∑ _ : Fin n, δ)) * magneticExtension K n (.inl ∘ l) x at hu
  rw [magneticExtension_spin] at hu
  simp only [Matrix.one_mulVec] at hu
  refine hu.trans (congrArg (· * K n l x) ?_)
  change r ^ (-(∑ _ : Fin n, δ)) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Real.rpow_mul_natCast hr.le,neg_mul,mul_comm δ]

theorem translate (h : (magneticExtension K).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (hx : Function.Injective x) (b : Point 2) :
    K n l (fun i => x i + b) = K n l x := by
  simpa only [one_smul,Real.one_rpow,one_pow,one_mul] using similarity h l hx b one_pos

theorem invert (h : (magneticExtension K).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (hx : Function.Injective x) (hh : ∀ i, x i ≠ 0) :
    K n l (inv ∘ x) = (∏ i, Atlas.factorAt (x i)^(-δ)) * K n l x := by
  have hu := (h.primary n (.inl ∘ l) x hx).2 hh
  change magneticExtension K n (.inl ∘ l) (inv ∘ x) =
    (∏ i, QFTInfra.Foundation.radius (x i)^(2*δ)) * magneticExtension K n (.inl ∘ l) x at hu
  rw [magneticExtension_spin] at hu
  refine hu.trans (congrArg (· * K n l x) (prod_congr rfl fun i _ => ?_))
  have hp := (Stress.Geometry.radius_pos (hh i)).le
  rw [Atlas.factorAt,Real.inv_rpow (sq_nonneg _),← Real.rpow_neg (sq_nonneg _),neg_neg,
    Real.rpow_mul hp,Real.rpow_two]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end

/-! Normalize a scalar correlation by the unit of each point in a
chart. Its north-chart expression agrees wherever defined. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Atlas (chart unit unit_pos change openDomain north north_norm)
open UniqueCFT.Kelvin (inv inv_inv)
variable {K : Kernel 2} {δ : ℝ} {n : ℕ} {l : Fin n → Fin 2}
  {x : Fin n → Point 2} {z w : Atlas.Space}

def sphere (K : Kernel 2) (δ : ℝ) (l : Fin n → Fin 2) (x : Fin n → Point 2) :=
  (∏ i, unit (x i)^(-δ)) * K n l x

theorem injective (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : Function.Injective x) (hh : ∀ i, x i ∈ openDomain z w) :
    Function.Injective (change z w ∘ x) :=
  fun i j he => hx (Atlas.change_injOn hz hw (hh i) (hh j) he)

theorem pole (h : (magneticExtension K).IsConformal (fun _ => δ))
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

theorem north_eq (h : (magneticExtension K).IsConformal (fun _ => δ))
    (l : Fin n → Fin 2) (hz : ‖z‖ = 1)
    (hx : Function.Injective x) (hh : ∀ i, x i ∈ openDomain z north) :
    sphere K δ l (change z north ∘ x) = sphere K δ l x := by
  by_cases hn : z = north
  · rw [hn,show change north north ∘ x = x from funext fun _ => Atlas.coord_chart _ _]
  rw [sphere,sphere,pole h l hz hn hx hh,← mul_assoc,← prod_mul_distrib]
  refine congrArg (· * K n l x) (prod_congr rfl fun i _ => ?_)
  rw [← Real.mul_rpow (unit_pos _).le (Atlas.quotient_pos _ _).le,Function.comp_apply,
    Atlas.quotient,mul_div_cancel₀ _ (unit_pos _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
