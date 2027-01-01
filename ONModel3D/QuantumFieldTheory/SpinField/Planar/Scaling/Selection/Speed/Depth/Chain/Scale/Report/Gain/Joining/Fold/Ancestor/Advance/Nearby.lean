module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Replace a test in both exterior conditionals, then pull their difference to the joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open UniqueCFT.Report (Law)

variable {Ω X Y Z : Type} [Fintype Ω] [Fintype X]
    {p : Law Ω} {q : Law X} {a : Ω → X} {b : Ω → Y} {c : X → Z}
    {W : Ω → Direction} {V f g : X → Direction}
    {k r : ℕ} {B E D : ℝ}

theorem gap_change (ha : ∀ u, p.mean (u ∘ a) = q.mean u) (hr : 0 < r)
    (hW : BoundedJet p k (2*(2*r)) B W)
    (hI : BoundedJet p k (2*r) B (fun x => (project univ p.mass b W x)⁻¹))
    (hV : BoundedJet q k (2*(2*r)) B V)
    (hJ : BoundedJet q k (2*r) B (fun x => (project univ q.mass c V x)⁻¹))
    (hf : BoundedJet q k (2*(2*r)) D (f-g))
    (hg : BoundedJet p k r E (fun x =>
      conditional p.mass b W (g ∘ a) x - conditional q.mass c V g (a x))) :
    BoundedJet p k r (E + (B*D*B + B*D*B)) (fun x =>
      conditional p.mass b W (f ∘ a) x - conditional q.mass c V f (a x)) := by
  have hh := conditional_gross b hW hI
    ((bounded_pull ha (by positivity : 0 < 2*(2*r)) k (f-g)).mpr hf)
  have ht := (bounded_pull ha hr k _).mpr (conditional_gross c hV hJ hf)
  have he : (fun x => conditional p.mass b W (g ∘ a) x -
      conditional q.mass c V g (a x) + (conditional p.mass b W ((f-g) ∘ a) x -
      (conditional q.mass c V (f-g) ∘ a) x)) =
      fun x => conditional p.mass b W (f ∘ a) x - conditional q.mass c V f (a x) := by
    funext x
    change _ + (conditional p.mass b W (fun y => (f ∘ a) y - (g ∘ a) y) x -
      conditional q.mass c V (fun y => f y - g y) (a x)) = _
    rw [conditional_sub,conditional_sub]
    abel
  rw [← he]
  exact hg.plus (hh.minus ht hr) hr

theorem outer_lift {U : Type} [Fintype U] {o : Law U} {π : U → Ω}
    (hπ : ∀ u, o.mean (u ∘ π) = p.mean u) (hr : 0 < r) {u v : Ω → Direction}
    (hg : BoundedJet p k r E (fun x => conditional p.mass b W u x - v x)) :
    BoundedJet o k r E (fun x =>
      conditional o.mass (b ∘ π) (W ∘ π) (u ∘ π) x - v (π x)) := by
  rw [conditional_pull hπ]
  exact (bounded_pull hπ hr k _).mpr hg


end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
