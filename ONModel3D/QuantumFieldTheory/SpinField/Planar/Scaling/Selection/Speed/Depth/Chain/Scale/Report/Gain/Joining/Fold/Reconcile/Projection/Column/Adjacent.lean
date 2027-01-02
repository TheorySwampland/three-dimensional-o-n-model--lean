module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Zone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Calibrate two nearby lists at the same time against exactly one
parent word. The inside region is shared by both relay tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Reference TreeJet WordJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Exchange.Cost (Rate)
open scoped Classical

variable {A : Type} [Fintype A] {S : Finset Site}
    {m j k n : ℕ} {Q : Model (↥S → A)} {U : Set Site}
    {K : Channel (width m) A} {p : Rate k} {F G : (↥S → A) → Direction}

open Reconcile.Shift (Scene Parent Calibrated rings direct previous word)
open Survey (extentBox)
open TreeJet.Layout (diameter outer)

variable [Nonempty A] {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {s n₀ P : ℕ} {ρ : Spacing}
    {u v : ι → Signal.Mark} {hc : Meet.Mixing.Interior K}
    {E : ℤ → Expansion ℕ A X} {hb : Baseline E s (-(j:ℤ))}
    {lab : Fin 2 → A → ℝ} {x : X}
open Relay.Positive (inner)
open Relay.Layout (Zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)
open QFTInfra.Foundation (radius)

variable {N : ℕ} {R τ r ρ₀ : Spacing}

omit [Nonempty A] in
theorem adjacent (h : Calibrated (j := j) hc hb lab x p n₀ P ρ)
    (hu : Scene m j n₀ ρ u) (hv : Scene m j n₀ ρ v)
    (h₁ : Disjoint (region m j ρ u) U) (h₂ : Disjoint (region m j ρ v) U)
    (hn : Fintype.card ι ≤ j) (he : ∀ i, Shift.Near m (u i) (v i)) :
    ∃ G, Nonempty (Forecast K (table hb (box (extentBox m j)) x) U p (Fintype.card ι) j
      (word lab E s j x u (supports hu)) G) ∧
      Nonempty (Forecast K (table hb (box (extentBox m j)) x) U p (Fintype.card ι) j
      (word lab E s j x v (supports hv)) G) :=
  ⟨_,calibrate h hu (fun i => (he i).parent) h₁ hn,calibrate h hv (fun i => (he i).other) h₂ hn⟩

omit [DecidableEq ι] [Fintype ι] in
theorem close_scene (h : Shift.Margin m j n₀ ρ u)
    (hd : ∀ i, (u i).2 = (v i).2 ∧ ‖(u i).1-(v i).1‖ ≤ 1) :
    Scene m j n₀ (inner ρ) v := by
  refine h.scene fun i => ⟨(hd i).1,(hd i).2.trans ?_⟩
  linarith only [show (1:ℝ) ≤ width m from Nat.one_le_cast.mpr (width_pos m)]

omit [DecidableEq ι] [Fintype ι] in
theorem clear (h : Zone m N j 0 R ρ₀ τ r)
    (hp : Scene m j n₀ ρ v) (hr : ρ.val ≤ R.val)
    {a : Network.Flow.Pattern}
    (t : ι → Fin a.size) (hx : ∀ i, 1 < radius (a.point (t i)))
    (he : ∀ i, (v i).2 = (Relay.Layout.mark 0 τ r (a.point (t i)) (a.color (t i))).2)
    (hv : ∀ i, ‖Relay.Layout.point 0 r (a.point (t i)) - (v i).1‖ ≤ 1) :
    Disjoint (region m j ρ v) (boundary m N j R r) :=
  Set.disjoint_iUnion_left.mpr fun i => separate h (hp.place i) hr (hx i) (he i) (hv i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
