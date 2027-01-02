module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The projected first variation of the fractional transformation
is the signed generator difference in the enclosing chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Critical Filter Set
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (axis)
open Selection.Letter.Packet.Field
open Plane.Vertex (unit)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (UnitRadius Regular flow flow_mul flow_symm flow_contract
  raised lowered raised_lift lift_raw shrink_raw transverse_bound flow_lift S_deriv
  lift_shrink shrink_mul dense_lift)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a m k t : ℝ} {l : Spacing}
    (s : Radial.System Q Δ) (j : Plane.Vertex.Joint Q)
local notation "E" => space Q Δ
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "L₀" => 𝓝[≠] (0:ℝ)
open Shift (transport)
variable {σ d : ℝ} {τ : ℝ → ℝ} {i : Fin 3} {R : Spacing}

include s in
theorem reduce (hl : Regular l.val) (i : Fin 3) (v : E) :
    raised K₁ Δ hl.radius i (flow K₁ Δ (1/2) (flow K₁ Δ l.val v)) =
      raised K₁ Δ (regular hl).radius i v := by
  have hh : UnitRadius (1/2:ℝ) := by constructor <;> norm_num
  rw [flow_mul s.geometry.conformal s.geometry.bounded hh hl.radius]
  exact merge s hl (hh.mul hl.radius) (regular hl) rfl i v

include s in
theorem rate (hl : Regular l.val) (R : Spacing)
    (hs : σ = if i = 0 then -1 else 1) (d : ℝ) (x y : E) :
    ⟪y,((R.val*σ*d) • raised K₁ Δ hl.radius i)
      (flow K₁ Δ (1/2) (flow K₁ Δ l.val x))⟫ +
    ⟪x,((-radius l/R.val*d) • raised K₁ Δ hl.radius i)
      (flow K₁ Δ (1/2) (flow K₁ Δ l.val y))⟫ =
    ⟪y,(R.val*σ*d) • Evolution.difference R (regular hl) i x⟫ := by
  rw [_root_.smul_apply,_root_.smul_apply,reduce s hl,reduce s hl,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    Evolution.inner_difference,Compare.defect,Exterior.coefficient,← hs,
    Shift.paired s (regular hl)]
  have hh : σ^2 = 1 := by rw [hs]; split <;> norm_num
  have hR := R.property.ne'
  ring_nf
  rw [hh]
  field_simp

def moved (l R : Spacing) (i : Fin 3) (σ : ℝ) (τ : ℝ → ℝ) (x : E) (t : ℝ) :=
  side s j l i (R.val*σ) τ t
    (flow K₁ Δ (middle σ τ t) ((side s j l i (-radius l/R.val) τ t).adjoint x))

theorem rate_moved (hl : Regular l.val) (R : Spacing)
    (hs : σ = if i = 0 then -1 else 1)
    (h₀ : τ 0 = 0) (he : ∀ t, τ (-t) = -τ t) (hd : HasDerivAt τ d 0) (x y : E) :
    Symmetric (fun t => ⟪y,moved s j l R i σ τ x t⟫)
      ⟪y,(R.val*σ*d) • Evolution.difference R (regular hl) i x⟫ := by
  let C := fun t => flow K₁ Δ (middle σ τ t)
  have hm := (middle_small σ h₀ hd).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have hc : Strong C (C 0) := by
    change Strong C (flow K₁ Δ (middle σ τ 0))
    rw [middle_zero σ h₀]
    exact heat s (by constructor <;> norm_num)
      ((middle_near σ h₀ hd).mono_left nhdsWithin_le_nhds) hm
  have hh : ∀ᶠ t in L₀, ∀ x y, ⟪C t x,y⟫ = ⟪x,C t y⟫ :=
    hm.mono fun _ ht => flow_symm s.geometry.conformal s.geometry.bounded ht
  have hu := product (side_deriv s j hl i (R.val*σ) h₀ hd)
    (side_deriv s j hl i (-radius l/R.val) h₀ hd) hc (fun t => by
      dsimp only [C]
      rw [middle_even σ he]) hh x y
  have hz : C 0 = flow K₁ Δ (1/2) := by simp only [C,middle_zero σ h₀]
  rw [side_zero s j hl i _ h₀,side_zero s j hl i _ h₀,hz,rate s hl R hs] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
