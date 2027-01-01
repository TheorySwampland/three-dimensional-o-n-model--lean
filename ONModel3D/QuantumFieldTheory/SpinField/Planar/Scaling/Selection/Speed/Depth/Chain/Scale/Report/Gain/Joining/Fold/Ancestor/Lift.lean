module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lift box conditionals to the joint experiment without changing any density coefficient. The centered input has zero exterior projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}

variable {X : Type} [Fintype X] {q : Law X} {a : Ω → X}

theorem average_pull (h : ∀ g, p.mean (g ∘ a) = q.mean g) (f : X → Direction) :
    average univ p.mass (f ∘ a) = average univ q.mass f :=
  Word.Cross.Push.series (q := p.mass) (r := q.mass) (u := a) h f

theorem mass_pull (h : ∀ g, p.mean (g ∘ a) = q.mean g) (b : X → Y) (x : Ω) :
    mass univ p.mass (b ∘ a) x = mass univ q.mass b (a x) := by
  have he := h (fun y => if b y = b (a x) then 1 else 0)
  simpa only [mass,sum_filter,Law.mean,Function.comp_apply,mul_ite,mul_one,mul_zero] using he

theorem project_pull (h : ∀ g, p.mean (g ∘ a) = q.mean g) (b : X → Y)
    (f : X → Direction) (x : Ω) :
    project univ p.mass (b ∘ a) (f ∘ a) x = project univ q.mass b f (a x) := by
  rw [project_average,project_average _ b,mass_pull h]
  refine congrArg (C (mass univ q.mass b (a x))⁻¹ * ·) ?_
  exact average_pull h (fun y => (if b y = b (a x) then 1 else 0) * f y)

theorem conditional_pull (h : ∀ g, p.mean (g ∘ a) = q.mean g) (b : X → Y)
    (W F : X → Direction) :
    conditional p.mass (b ∘ a) (W ∘ a) (F ∘ a) = conditional q.mass b W F ∘ a := by
  funext x
  change project univ p.mass (b ∘ a) ((fun y => W y * F y) ∘ a) x *
    (project univ p.mass (b ∘ a) (W ∘ a) x)⁻¹ = _
  rw [project_pull h,project_pull h]
  rfl

theorem initial_projection (p : Law Ω) (b : Ω → Y)
    {W : Ω → Direction} (hw : ∀ y, constantCoeff (W y) = 1) (x : Ω) :
    conditional p.mass b W (fun y => f y - conditional p.mass b W f y) x = 0 := by
  rw [conditional,centered p.positive hw,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
