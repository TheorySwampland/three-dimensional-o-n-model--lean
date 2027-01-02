module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Test
import Mathlib.Tactic.Positivity

/-! At the last mesh each support contributes its full graph measure,
with the storage weight removed. The complex extension is uniform in
the terminal functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed test test_embed test_norm)
open Network Network.Flow
open Spherical.Projection.Registration (Model complexify)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p B R C L : ℝ}

local notation "W₀" => Spherical.Projection.Carrier.Common E
local notation "V₀" => Body n ha (Spherical.Projection.Carrier.Common E)
local notation "ρ" => (1/(n:ℝ))

set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 140000
def send (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ) (i : Finset (Cell n)) :
    Body n ha (Spherical.Projection.Carrier.Common E) →L[ℝ] N Graph :=
  Spherical.Projection.Carrier.scale b p k i.card
    (Spherical.Projection.Carrier.total.comp (Record.coordinate i))

theorem send_bound (ha : 0 ≤ A) (hb : 0 < b) (hp : 0 ≤ p)
    (k : ℕ) (i : Finset (Cell n)) :
    ‖send (E := E) ha b p k i‖ ≤ 2 := by
  have he : ‖Spherical.Projection.Carrier.total.comp
      (Record.coordinate (ha := ha) (G := W₀) i)‖ ≤ 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ((canvas n ha).coordinate ℝ (fun _ => W₀) _)).trans
        Spherical.Projection.Carrier.total_norm)
  have hh := Spherical.Projection.Carrier.scale_bound
    (by exact_mod_cast hb : (1:ℝ) ≤ b) hp (Nat.cast_nonneg (α := ℝ) k)
    (by norm_num : (0:ℝ) ≤ 4) i.card he
  rw [zero_mul,Real.exp_zero,mul_one] at hh
  exact hh

theorem project_send (M : Model F) (hn : 0 < n) (b : ℕ) (p : ℝ) (k : ℕ)
    (i : Finset (Cell n)) (v : V₀) :
    Convolution.project M ρ (send ha b p k i v) =
      Reading.unscale M ρ hn b p k i (Record.coordinate i v) := by
  rw [send,Spherical.Projection.Carrier.scale,_root_.smul_apply,map_smul]
  let z := Spherical.Projection.Carrier.total (Record.coordinate i v)
  let a : ℝ := (Spherical.Projection.Price.weight b p (4*k) i.card)⁻¹
  change a • Convolution.project M ρ z =
    a • Convolution.project M ρ (Convolution.reprice M (Reading.step_pos hn) ρ z)
  rw [Convolution.reprice_self]

theorem test_bound (T : Table.Map Graph) : ‖test ((N.eval Graph).flip T)‖ ≤ ‖T‖ := by
  refine (test_norm _).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
  change ‖N.eval Graph x T‖ ≤ ‖T‖ * ‖x‖
  rw [mul_comm]
  exact (N.eval Graph x).le_of_opNorm_le (((N.eval Graph).le_of_opNorm_le
    (N.norm_eval_le _) x).trans_eq (one_mul _)) T

variable (M) (ha) (E) (b) (p) (k) (t : Finset (Finset (Cell n))) [Nonempty ↥t]

def family : ContinuousMultilinearMap ℝ (fun _ : t => V₀) (N Graph) :=
  (M.collect ρ ↥t).compContinuousLinearMap fun i => send ha b p k i.val

def coefficient (T : Table.Map Graph) :
    ContinuousMultilinearMap ℂ (fun _ : t => Hull (V₀)) ℂ :=
  (test ((N.eval Graph).flip T)).compContinuousMultilinearMap
    (complexify (family (M := M) (ha := ha) (E := E) (b := b) (p := p) (k := k) t)).choose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last
end
