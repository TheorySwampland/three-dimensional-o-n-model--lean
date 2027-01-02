module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Scene
import Mathlib.Tactic.FieldSimp

/-! Use one physical spacing on the input of a given restart. The normalization of each local query is related to that spacing by a single scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue Sensor Spot)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

structure MeshScale (m : ℕ) where
  side : ℕ → ℝ
  positive : ∀ j, 0 < side j
  step : ∀ j, side (j+1) = side j * width m

namespace MeshScale

variable (u : MeshScale m)

theorem later (i j : ℕ) : u.side (i+j) = u.side i * (width m:ℝ)^j := by
  induction j with
  | zero => rw [pow_zero,mul_one,Nat.add_zero]
  | succ j ih => rw [← Nat.add_assoc,u.step,ih,pow_succ,mul_assoc]

theorem ratio (ℓ N j : ℕ) : u.side N * size m ℓ N j = u.side j := by
  have hN := u.later 0 N
  have hj := u.later 0 j
  rw [Nat.zero_add] at hN hj
  rw [hN,hj,size,tick,stride,stride,Layout.radius_width,Layout.radius_width,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have hm : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hl : 0 < (width ℓ:ℝ) := Nat.cast_pos.mpr (width_pos _)
  field_simp

def center (L : Layout m) (x : L.Index) : Space := axis (u.side (L.level x)) (L.slot x)

def site (ℓ : ℕ) (p : Site) : Space := axis (u.side 0 / width ℓ) p

theorem axis_eq (a b : ℝ) (p : Site) : a • axis b p = axis (a*b) p := by
  funext k
  exact (mul_assoc a b (p k:ℝ)).symm

theorem at_point (L : Layout m) (ℓ N : ℕ) (x : L.Index) :
    u.side N • point L ℓ N x = u.center L x := by
  rw [point,axis_eq,u.ratio]
  rfl

theorem at_site (ℓ N : ℕ) (p : Site) : u.side N • loc m ℓ N p = u.site ℓ p := by
  have he := u.ratio ℓ N 0
  rw [size,stride,Layout.radius_width,pow_zero,mul_one,← mul_assoc] at he
  rw [loc,axis_eq,site,← he]
  exact congrArg (fun v => axis v p)
    (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (width_pos ℓ)).ne').symm

theorem distance (ℓ N : ℕ) (x y : L.Index) :
    dist (u.center L x) (u.center L y) =
      u.side N * dist (point L ℓ N x) (point L ℓ N y) := by
  rw [← u.at_point L ℓ N x,← u.at_point L ℓ N y,dist_smul₀,
    Real.norm_of_nonneg (u.positive _).le]

theorem offset (ℓ N : ℕ) (o : Space) (x : L.Index) :
    dist (u.side N • o) (u.center L x) = u.side N * dist o (point L ℓ N x) := by
  rw [← u.at_point L ℓ N x,dist_smul₀,Real.norm_of_nonneg (u.positive _).le]

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
