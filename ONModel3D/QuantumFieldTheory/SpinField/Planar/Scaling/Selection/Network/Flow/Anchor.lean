module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template
import Mathlib.Tactic.FieldSimp

/-! Read the vacuum and the point at the center against every outer
template. The change of unit of the point is independent of the chain length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
open Stress.Fusion.Odd
open Mobius.Table (Kit act stretch run state)
open MvPolynomial

namespace Frame

variable {κ : Type} (F : Frame κ) (N : Tuning κ)

/-- Conversion from the unit of the central point to that of the first mark. -/
def pointFactor (Δ : ℝ) : ℝ := ((F.finer N.soft).val / (F.finer N.core).val)^Δ

theorem pointFactor_pos (Δ : ℝ) : 0 < F.pointFactor N Δ :=
  Real.rpow_pos_of_pos (div_pos (F.finer N.soft).property (F.finer N.core).property) _

theorem stretch_point (Δ : ℝ) (n : ℕ) (c : Fin 2) :
    stretch Δ (F.innerUnit N n).val (F.pointFactor N Δ • X (c,0)) =
      (F.leafUnit N n).val^Δ • X (c,0) := by
  have hr : 0 < (F.finer N.core).val := (F.finer N.core).property
  have he : (F.finer N.soft).val / (F.finer N.core).val * (F.innerUnit N n).val =
      (F.leafUnit N n).val := by
    rw [F.innerUnit_val,F.leafUnit_val]
    field_simp
  rw [map_smul,stretch,Mobius.Table.push_X,← smul_eq_C_mul,smul_zero,smul_smul,pointFactor,
    ← Real.mul_rpow (div_nonneg (F.finer N.soft).property.le hr.le) (F.innerUnit N n).property.le,he]

end Frame

namespace Realization

variable {κ : Type} [Fintype κ] {F : Frame κ} {N : Tuning κ} {K : Kernel 2} {Δ : ℝ}
    {k : Kit κ} {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    (h : Realization F N K Δ k f g D)

local notation "V" => reference K Δ k F.protect F.ratio.val
local notation "R" => Channel.rest (radial K Δ F.ratio.val) f g D
include h

theorem point_read (a : κ) (c : Fin 2) (n : ℕ) :
    ∑ i, F.ends.left a i * V (F.pointChain N i c n) =
      g ((R ^ n) (F.pointFactor N Δ • Magnet.state K Δ c)) a := by
  have hs := h.linear.read_run h.geometry F.ratio_ge (F.innerUnit N n).property
    (Paired.smul (F.pointFactor N Δ) (Paired.center c)) n (h.linear.outside a)
  rw [F.stretch_point,← h.prints.outer a,map_sum,Finset.sum_mul,map_sum] at hs
  rw [h.linear.read]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hs
  rw [h.fit.pointChain h.soft h.sound,map_smul,smul_mul_assoc,map_smul,smul_eq_mul]
  rfl

theorem vacant_read (a : κ) (n : ℕ) :
    ∑ i, F.ends.left a i * V (F.vacantChain i n) =
      g ((R ^ n) (state K Δ 1)) a := by
  have hs := h.linear.read_run h.geometry F.ratio_ge one_pos
    (Paired.inside Mobius.Table.clean_one) n (h.linear.outside a)
  rw [map_one,one_mul,← h.prints.outer a,map_sum,Finset.sum_mul,map_sum] at hs
  rw [h.linear.read]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hs
  rw [h.fit.vacantChain h.sound,map_smul,smul_mul_assoc,map_smul,smul_eq_mul]

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
