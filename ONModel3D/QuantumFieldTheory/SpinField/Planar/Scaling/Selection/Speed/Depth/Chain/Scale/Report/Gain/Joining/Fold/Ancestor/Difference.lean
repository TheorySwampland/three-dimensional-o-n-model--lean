module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The price of changing the coarse potential is linear in the residual after exterior renormalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}


variable {T : Type} {e : Ω → T} {c : Ω → Y} {W V L : Ω → Direction} {E M N P : ℝ}

theorem change_bound (hr : 0 < r)
    (hE : BoundedJet p k (2*(2*r)) E
      (fun x => V x - project univ p.mass e W x * L x))
    (h₁ : BoundedJet p k (2*(2*r)) A (conditional p.mass e W f))
    (h₂ : BoundedJet p k (2*(2*r)) B (conditional p.mass c W f))
    (hP : BoundedJet p k (2*r) P (fun x => (project univ p.mass c V x)⁻¹)) :
    BoundedJet p k r (E*(A+B)*P) (error p.mass e c W V L f) :=
  ((hE.product (h₁.minus h₂ (by omega))).project_bound c).product hP

theorem change_gross (hr : 0 < r)
    (hE : BoundedJet p k (2*(2*r)) E
      (fun x => V x - project univ p.mass e W x * L x))
    (hm : BoundedJet p k (2*(2*(2*(2*r)))) M W)
    (hn : BoundedJet p k (2*(2*(2*r))) N (fun x => (project univ p.mass e W x)⁻¹))
    (hn' : BoundedJet p k (2*(2*(2*r))) N (fun x => (project univ p.mass c W x)⁻¹))
    (hP : BoundedJet p k (2*r) P (fun x => (project univ p.mass c V x)⁻¹))
    (hf : BoundedJet p k (2*(2*(2*(2*r)))) B f) :
    BoundedJet p k r (E*(M*B*N + M*B*N)*P) (error p.mass e c W V L f) :=
  change_bound hr hE (conditional_gross e hm hn hf) (conditional_gross c hm hn' hf) hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
