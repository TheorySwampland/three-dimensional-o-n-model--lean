module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Claim
import Mathlib.Tactic.Ring

/-! Reduce a rotated coefficient of the original column to a difference
between two lists of lattice points at distance at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Filter Finset Critical Network
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox Index)
open Lag.Axis (list scale)
open TreeJet.Layout (budget)
open Reconcile.Cubic (turnMark)
open Real (exp)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {m j : ℕ} {τ : Spacing}
    {a : Group3} {w : Mobius.Table.Outside}

open Flow.Mark.Group (pattern)
open PowerSeries WordJet
open TreeJet (late)
open Lag (insertMarked)
open Letter.Packet.Field.Annulus.Symmetry (factor)

variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [Nonempty A] {k s : ℕ}
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Reference.Expansion ℕ A X}
    {μ : Fin 2 → A → ℝ} {x y : X}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction}

def Close (F : Flow.Frame κ) (b : Flow.Mark.Book κ)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction) (g : Filter ℕ) (T : ℕ → ℕ)
    (k : ℕ) : Prop :=
  ∃ δ > (0:ℝ), ∀ᶠ z in late g T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
    ∀ a : Group3, ∀ c, ∀ w : (b.outer c).support,
      let v := Flow.Pattern.inverted w.val
      let r := scale F 0 z.2
      let f := fun u => coeff k (E z.1 z.2 u x y)
      |r.val^3 * (f ((list b.unit r v).map (turnMark a)) -
        f (list b.unit r (pattern a v)))| ≤ exp (-δ*z.2)

theorem compare (hm : F.period = width m) (hj : 1 ≤ j)
    (hb : TreeJet.Baseline U s (-(j:ℤ))) (hc : TreeJet.Consistent U s (-(j:ℤ)))
    (hμ : Cubic.Colored β μ) (hw : Cubic.Whole β U s j (Probe.size (budget m 1) j) k)
    (hV : Fixed β k (V s j x y))
    (a : Group3) (τ : Spacing) (w : Mobius.Table.Outside) :
    let v := Flow.Pattern.inverted w
    let r := scale F 0 j
    let f := fun u => coeff k (insertMarked μ U s j u (V s j) x y)
    |r.val^3 * (f (list τ r v) - factor a.2 v.color * f (list τ r (pattern a v)))| =
      |r.val^3 * (f ((list τ r v).map (turnMark a)) - f (list τ r (pattern a v)))| := by
  intro v r f
  let u := list τ r v
  have hu : f (u.map (turnMark a)) = factor a.2 v.color * f u := by
    have h := rotate_insert hb hc hw hμ hV (central m j) (Cubic.Matching.mapped a u)
      (rear_box hm hj) (turned_box hm hj) k le_rfl
    rw [coeff_C_mul] at h
    exact h.trans (congrArg (· * f u) (sign_list a τ r v))
  have hp : |factor a.2 v.color| = 1 := by rw [← sign_list a τ r v]; exact abs_sign _ _
  have hh : factor a.2 v.color * factor a.2 v.color = 1 := by rw [← sq,← sq_abs,hp,one_pow]
  let z := list τ r (pattern a v)
  change |r.val^3 * (f u - factor a.2 v.color * f z)| =
    |r.val^3 * (f (u.map (turnMark a)) - f z)|
  rw [hu,abs_mul,abs_mul (r.val^3)]
  refine congrArg (|r.val^3| * ·) ?_
  conv_rhs =>
    rw [show factor a.2 v.color * f u - f z =
      factor a.2 v.color * (f u - factor a.2 v.color * f z) by rw [mul_sub,← mul_assoc,hh,one_mul]]
  rw [abs_mul,hp,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
