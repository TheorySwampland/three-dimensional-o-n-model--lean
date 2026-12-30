module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Center

/-! The radial state of an inner magnetic table, allowing one magnetic point
at the center. Scaling and subtraction preserve the pairing with outer words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical.Interaction (Kernel)
open Mobius (sphere Ball Inner Outer)
open Mobius.Table (act Clean stretch state inner_state push_X clean_mono clean_push
  inner_ball state_stretch radius_zero)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space flow UnitRadius)
open Stress.Fusion.Odd
open MvPolynomial
open scoped InnerProductSpace

/-- The class of inner tables carrying radial vectors. The central point
is included by its limit instead of the inversion of the origin. -/
inductive Paired (K : Kernel 2) (Δ : ℝ) : Mobius.Table → Space (magneticExtension K) Δ → Prop
  | inside {T} (h : T ∈ Clean (Inner 0 1)) : Paired K Δ T (state K Δ T)
  | center (i : Fin 2) : Paired K Δ (X (i,0)) (Magnet.state K Δ i)
  | sub {S T x y} (h : Paired K Δ S x) (g : Paired K Δ T y) : Paired K Δ (S-T) (x-y)
  | smul (a : ℝ) {T x} (h : Paired K Δ T x) : Paired K Δ (a • T) (a • x)

namespace Paired

variable {K : Kernel 2} {Δ t : ℝ} {T Y : Mobius.Table} {x : Space (magneticExtension K) Δ}
    (h : Paired K Δ T x)

theorem clean (h : Paired K Δ T x) : T ∈ Clean (Ball 0 1) := by
  induction h with
  | inside h => exact clean_mono (inner_ball _ _) h
  | center i =>
    refine leg_clean i ?_
    change radius ((0 : Point 2) - 0) < 1
    rw [sub_zero,radius_zero]
    exact one_pos
  | sub _ _ ih jh => exact sub_mem ih jh
  | smul a _ ih => exact Submodule.smul_mem _ a ih

include h
theorem read (g : Thermal.Dose.Leg.Geometry K Δ) (hY : Y ∈ Clean (Inner 0 1)) :
    Mobius.Table.value K (act Δ (sphere 0 1 one_pos) Y * T) = ⟪state K Δ Y,x⟫_ℝ := by
  induction h with
  | inside h => exact (inner_state g.conformal hY h).symm
  | center i => exact (inner_center g i hY).symm
  | sub _ _ ih jh => rw [mul_sub,map_sub,inner_sub_right,ih,jh]
  | smul a _ ih => rw [mul_smul_comm,map_smul,real_inner_smul_right,ih,smul_eq_mul]

theorem shrink (g : Thermal.Dose.Leg.Geometry K Δ) (ht : UnitRadius t) :
    Paired K Δ (stretch Δ t T) (flow (magneticExtension K) Δ t x) := by
  induction h with
  | inside h =>
    rw [← state_stretch g.conformal g.bounded ht h]
    refine .inside (clean_mono ?_ (clean_push _ (smul_right_injective _ ht.1.ne').injOn h))
    rintro _ ⟨y,hy,rfl⟩
    have hy' : radius y < 1 := by simpa only [sub_zero] using hy.2
    refine ⟨smul_ne_zero ht.1.ne' hy.1,?_⟩
    rw [sub_zero,Stress.Geometry.radius_smul ht.1.le]
    exact (mul_le_of_le_one_left (Mobius.radius_nonneg _) ht.2).trans_lt hy'
  | center i =>
    rw [stretch,push_X,← smul_eq_C_mul,smul_zero,g.eigen i t ht]
    exact .smul _ (.center _)
  | sub _ _ ih jh =>
    rw [map_sub,map_sub]
    exact .sub ih jh
  | smul a _ ih =>
    rw [map_smul,map_smul]
    exact .smul _ ih

theorem read_stretch (g : Thermal.Dose.Leg.Geometry K Δ) (ht : 0 < t)
    (hY : Y ∈ Clean (Inner 0 1)) :
    Mobius.Table.value K (stretch Δ t (act Δ (sphere 0 1 one_pos) Y) * stretch Δ t T) =
      ⟪state K Δ Y,x⟫_ℝ := by
  have ho : act Δ (sphere 0 1 one_pos) Y ∈ Clean (Outer 0 1) := by
    refine clean_mono ?_ (Mobius.Table.clean_act _ hY (fun hp => hp.1 rfl))
    rintro _ ⟨y,hy,rfl⟩
    exact Mobius.sphere_inner one_pos hy
  have hd : Disjoint (Outer 0 1) (Ball 0 1) := Set.disjoint_left.mpr fun z hx hy =>
      lt_asymm (show 1 < radius (z-0) from hx) (show radius (z-0) < 1 from hy)
  rw [← map_mul,Mobius.Table.value_stretch g.conformal ht (Mobius.Table.clean_mul ho h.clean hd)]
  exact h.read g hY

end Paired

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
