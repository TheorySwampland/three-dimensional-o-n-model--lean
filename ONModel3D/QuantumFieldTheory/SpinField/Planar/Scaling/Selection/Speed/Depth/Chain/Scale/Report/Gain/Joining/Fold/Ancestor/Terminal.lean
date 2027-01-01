module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal exterior conditional preserves a spatial constant. A small centered projection therefore estimates the mean left by reverse mixing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}

variable {W : Ω → Direction} {M N : ℝ} {b : Ω → Y}

theorem conditional_const (p : Law Ω) (b : Ω → Y) (hW : ∀ x, constantCoeff (W x) = 1)
    (v : Direction) (x : Ω) :
    conditional p.mass b W (fun _ => v) x = v := by
  have hp : constantCoeff (project univ p.mass b W x) ≠ 0 := by
    rw [project_one p.positive hW]
    exact one_ne_zero
  rw [conditional,project_mul (b := b) (V := fun _ => v) p.mass W (fun _ _ _ => rfl),
    mul_right_comm,PowerSeries.mul_inv_cancel _ hp,one_mul]

theorem conditional_sub (p : Law Ω) (b : Ω → Y) (W f g : Ω → Direction) (x : Ω) :
    conditional p.mass b W (fun y => f y-g y) x =
      conditional p.mass b W f x - conditional p.mass b W g x := by
  simp only [conditional,mul_sub,project_sub,sub_mul]

theorem conditional_gross (b : Ω → Y)
    (hm : BoundedJet p k (2*(2*r)) M W)
    (hn : BoundedJet p k (2*r) N (fun x => (project univ p.mass b W x)⁻¹))
    (h : BoundedJet p k (2*(2*r)) B f) :
    BoundedJet p k r (M*B*N) (conditional p.mass b W f) :=
  ((hm.product h).project_bound b).product hn

theorem terminal (hr : 0 < r) (hB : 0 < B)
    (hW : ∀ x, constantCoeff (W x) = 1)
    (hm : BoundedJet p k (2*(2*r)) M W)
    (hn : BoundedJet p k (2*r) N (fun x => (project univ p.mass b W x)⁻¹))
    (ha : BoundedJet p k r A (conditional p.mass b W f))
    {v : Direction} (hf : BoundedJet p k (2*(2*r)) B (fun x => f x - v)) :
    BoundedJet p k r (2*B + (A + M*B*N)) f := by
  have hv : BoundedJet p k r (A + M*B*N) (fun _ => v) := by
    have hh := ha.minus (conditional_gross b hm hn hf) hr
    have hsub : (fun x => conditional p.mass b W f x -
        conditional p.mass b W (fun y => f y - v) x) = (fun _ => v) := by
      funext x
      rw [conditional_sub p b W f (fun _ => v),conditional_const p b hW,sub_sub_cancel]
    rwa [hsub] at hh
  have hlo : BoundedJet p k r (2*B) (fun x => f x - v) :=
    Moment.lower hf hB hr (by omega)
  simpa only [sub_add_cancel] using hlo.plus hv hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
