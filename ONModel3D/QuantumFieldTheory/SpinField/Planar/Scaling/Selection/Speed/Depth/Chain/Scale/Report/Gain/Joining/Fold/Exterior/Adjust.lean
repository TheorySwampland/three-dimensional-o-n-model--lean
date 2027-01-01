module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Terminal
import Mathlib.Tactic.Ring

/-! An exterior factor can be discarded exactly before estimating the residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m n N L k : ℕ} {D U : Finset Site}
    {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open Update (Layers)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {H : Layers A} {r : ℕ} {a d T : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal (energySeries energy_zero energy_succ weight_one)
open Marginal.Correction (stack reciprocal project_inverse weight_bound)
variable {G : ℕ → Layers A}

variable {X I : Type} [Fintype X] {p : Law X} {b : X → I}
    {V W F Z : X → Direction} {E J : ℝ}

theorem adjust (p : Law X) (hw : ∀ x, constantCoeff (W x) = 1)
    (hv : ∀ x, constantCoeff (V x) = 1) (hz : ∀ x y, b x = b y → Z x = Z y)
    (F : X → Direction) (x : X) :
    conditional p.mass b V F x - conditional p.mass b W F x =
      project univ p.mass b (fun y =>
        (V y - W y * Z y)*(F y - conditional p.mass b W F y)) x *
        (project univ p.mass b V x)⁻¹ := by
  have hh : (fun y => W y*Z y*(F y - conditional p.mass b W F y)) =
      fun y => W y*(F y - conditional p.mass b W F y)*Z y := funext fun _ => mul_right_comm ..
  have hx := project_mul (b := b) (V := conditional p.mass b W F) p.mass V
    (fun _ _ e => conditional_same _ _ _ e) x
  have ht : constantCoeff (project univ p.mass b V x) ≠ 0 := by
    rw [project_one p.positive hv]
    exact one_ne_zero
  simp only [sub_mul,project_sub,hh,project_mul (b := b) (V := Z) p.mass _ hz,
    centered p.positive hw,zero_mul,sub_zero]
  simp only [mul_sub,project_sub,hx]
  rw [sub_mul,mul_right_comm (project univ p.mass b V x),PowerSeries.mul_inv_cancel _ ht,one_mul]
  rfl

theorem adjust_bound (hr : 0 < r)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ x, constantCoeff (V x) = 1)
    (hz : ∀ x y, b x = b y → Z x = Z y)
    (h : BoundedJet p k (2*(2*r)) E (fun x => V x - W x*Z x))
    (hf : BoundedJet p k (2*(2*r)) B F)
    (hc : BoundedJet p k (2*(2*r)) M (conditional p.mass b W F))
    (hi : BoundedJet p k (2*r) J (fun x => (project univ p.mass b V x)⁻¹)) :
    BoundedJet p k r (E*(B+M)*J) (fun x => conditional p.mass b V F x -
      conditional p.mass b W F x) := by
  simp_rw [adjust p hw hv hz F]
  exact ((h.product (hf.minus hc (by omega))).project_bound b).product hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
