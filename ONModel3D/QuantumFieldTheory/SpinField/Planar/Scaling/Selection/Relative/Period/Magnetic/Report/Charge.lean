module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the three kinds of local terms with one nearest-neighbor
weight. A remainder or a literal letter saves an extra inverse power
of the mesh width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Packing (Grid gap nearest nearest_le nearest_le_one grid_lower)

variable {κ : Type} {F : Frame κ} {m : ℕ}

variable {α Δ σ L : ℝ}

def charge (C α : ℝ) (s : Finset (Grid m)) (i : Grid m) :=
  C / (width m:ℝ)^3 * (nearest (gap m) s i)^(-α)

def saving (m : ℕ) (σ : ℝ) := (width m:ℝ)^(-σ)

theorem saving_pos (m : ℕ) (σ : ℝ) : 0 < saving m σ := Real.rpow_pos_of_pos (mesh_pos _) _

theorem mesh_one (m : ℕ) : 1 ≤ (width m:ℝ) := by
  exact_mod_cast (show 1 ≤ width m from width_pos _)

theorem saving_le (m : ℕ) (hσ : 0 ≤ σ) : saving m σ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (mesh_one _) (neg_nonpos.mpr hσ)

variable (s : Finset (Grid m)) (i : Grid m)

theorem nearest_pos : 0 < nearest (gap m) s i :=
  (inv_pos.mpr (mesh_pos m)).trans_le (grid_lower _ _)

theorem charge_pos {C : ℝ} (hC : 0 < C) : 0 < charge C α s i :=
  mul_pos (div_pos hC (pow_pos (mesh_pos _) _)) (Real.rpow_pos_of_pos (nearest_pos _ _) _)

private theorem scaled {B b t : ℝ} (p : ℝ) (n : ℕ)
    (hB : 0 < B) (hb : 0 < b) (ht : 0 < t) (he : B^n = b*t) :
    b^(Δ-3) * ((B^(Δ+p))⁻¹)^n * t^(-L) =
      b^(-p) * (1 / b^3 * t^(-(Δ+p+L))) := by
  rw [inv_pow,← Real.rpow_mul_natCast hB.le,mul_comm (Δ+p),
    Real.rpow_natCast_mul hB.le,he,← Real.rpow_neg (mul_pos hb ht).le,
    Real.mul_rpow hb.le ht.le]
  calc
    _ = b^(Δ-3 + -(Δ+p)) * t^(-(Δ+p) + -L) := by
      rw [Real.rpow_add hb,Real.rpow_add ht]; ring
    _ = _ := by
      rw [show Δ-3 + -(Δ+p) = -p - 3 by ring,Real.rpow_sub hb,Real.rpow_ofNat,
        show -(Δ+p)+ -L = -(Δ+p+L) by ring]
      ring

namespace Grading

variable (D : Grading F m)

def premium (α : ℝ) := (D.fraction / F.ratio.val)^(-α)

theorem premium_pos (α : ℝ) : 0 < D.premium α :=
  Real.rpow_pos_of_pos (div_pos D.positive F.ratio.property) _

theorem premium_one (hα : 0 ≤ α) : 1 ≤ D.premium α :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos D.positive F.ratio.property)
    ((div_le_one F.ratio.property).mpr (D.small.trans D.base.le)) (neg_nonpos.mpr hα)

theorem active {p : ℝ} (hα : 0 ≤ α) (hp : Δ+p+L ≤ α) :
    (width m:ℝ)^(Δ-3) * ((F.ratio.val^(Δ+p))⁻¹)^(D.depth s i) *
      (tile F m (D.depth s i)).val^(-L) ≤
    saving m p * charge (D.premium α) α s i := by
  have hb := mesh_pos m
  have ht := (tile F m (D.depth s i)).property
  have h1 : (tile F m (D.depth s i)).val ≤ 1 :=
    (D.select_small s i true).trans D.small
  have he : F.ratio.val^(D.depth s i) = (width m:ℝ) * (tile F m (D.depth s i)).val :=
    (mul_div_cancel₀ _ hb.ne').symm
  rw [scaled p _ F.ratio.property hb ht he]
  refine mul_le_mul_of_nonneg_left ?_ (saving_pos _ _).le
  have hl := Real.rpow_le_rpow_of_nonpos
    (mul_pos (div_pos D.positive F.ratio.property) (nearest_pos s i))
    (D.lower s i) (neg_nonpos.mpr hα)
  rw [Real.mul_rpow (div_pos D.positive F.ratio.property).le (nearest_pos s i).le] at hl
  refine (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_ge ht h1 (neg_le_neg hp)).trans hl)
      (show 0 ≤ 1 / (width m:ℝ)^3 by positivity)).trans_eq ?_
  rw [charge,premium]
  ring

theorem main (hα : 0 ≤ α) (hp : Δ+L ≤ α) :
    (width m:ℝ)^(Δ-3) * ((F.ratio.val^Δ)⁻¹)^(D.depth s i) *
      (tile F m (D.depth s i)).val^(-L) ≤ charge (D.premium α) α s i := by
  simpa only [add_zero,saving,neg_zero,Real.rpow_zero,one_mul] using
    D.active s i (L := L) (Δ := Δ) (p := 0) hα (by rwa [add_zero])

theorem remainder (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hp : Δ+2*σ+L ≤ α) :
    (width m:ℝ)^(Δ-3) * ((F.ratio.val^(Δ+2*σ))⁻¹)^(D.depth s i) *
      (tile F m (D.depth s i)).val^(-L) ≤ saving m σ * charge (D.premium α) α s i :=
  (D.active s i hα hp).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (mesh_one m) (by linarith))
    (charge_pos s i (D.premium_pos _)).le)

theorem literal (hα : 0 ≤ α) (hp : 2*Δ+L+σ ≤ 3) :
    ((width m:ℝ)^(Δ-3))^2 * (tile F m 0).val^(-L) ≤
      saving m σ * charge (D.premium α) α s i := by
  have hb := mesh_pos m
  rw [tile_zero,← Real.rpow_mul_natCast hb.le, Nat.cast_ofNat, Real.inv_rpow hb.le,
    ← Real.rpow_neg hb.le,neg_neg,← Real.rpow_add hb]
  refine (Real.rpow_le_rpow_of_exponent_le (mesh_one m)
    (show (Δ-3)*2+L ≤ -σ-3 by linarith)).trans ?_
  rw [Real.rpow_sub hb,Real.rpow_ofNat,div_eq_mul_one_div,charge]
  refine mul_le_mul_of_nonneg_left ?_ (saving_pos _ _).le
  exact (div_le_div_of_nonneg_right (D.premium_one hα) (by positivity)).trans
    (le_mul_of_one_le_right (by have := D.premium_pos α; positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (nearest_pos s i) (nearest_le_one _ _ _) (neg_nonpos.mpr hα)))

end Grading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
