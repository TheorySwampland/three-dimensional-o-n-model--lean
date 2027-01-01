module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Reference

/-! The last test may use the initial box when the arm has no steps.
The same clearance holds for the actual row, a shifted fine row and
the unshifted parent row. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context

open Critical Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Thermal.Dose.Prediction (Clear)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {A κ : Type} [Fintype A] {m N j B n i L : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}
    (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)

local notation "v" => level F.ratio r i
local notation "w" => wall L B R r i
local notation "z₀" => center 0 L p

include h hi

theorem clear (hL : (B:ℝ)^n ≤ R.val*width L) (z : κ) (e : (b.outer z).support) :
    Clear (fun u : Option (Fin e.val.val.length) =>
        u.elim z₀ (site L p R w ∘ e.val.val.outer))
      (fun u => u.elim w (fun _ => smallWall L ρ b.unit v)) Finset.univ :=
  h.plan.clear hi hL h.spread (h.margin.outer z e) e.val.val.outside
    (fun a => (Flow.Pattern.inverted_high e.val a).2.le) (h.plan.wall_pos L hi) le_rfl

theorem contained (hL : (B:ℝ)^n ≤ R.val*width L) (z : κ) (e : (b.inner z).support)
    (a : Fin e.val.val.length) :
    StatisticalMechanics.move (site L p R w (e.val.val.point a) - z₀)
      (box (smallWall L ρ b.unit v)) ⊆ box (w-1) :=
  h.plan.contained hi hL ((e.val.property a).2.le.trans h.small)

omit hi

local notation "s" => level F.ratio r n
local notation "W" => wall L B R r (n-1)

theorem terminal (z : κ) (e : (b.outer z).support)
    {Z : Fin e.val.val.length → Site} {d : Fin e.val.val.length → ℕ}
    (hx : ∀ l, Near L p ρ s (e.val.val.outer l) (Z l))
    (hd : ∀ l, 0 < d l) (hu : ∀ l, (d l:ℝ) ≤ 2*ρ.val*(s).val*width L) :
    Clear (fun u : Option (Fin e.val.val.length) => u.elim z₀ Z)
      (fun u => u.elim W d) Finset.univ :=
  (h.plan.zone n le_rfl).clear h.spread (h.margin.outer z e) e.val.val.outside hx
    (h.plan.wall_pos L (Nat.sub_le n 1)) ((Nat.cast_le.mpr (h.plan.previous_le L n)).trans
      (wall_le h.plan.ratio L R r n)) hd hu

theorem fine (z : κ) (e : (b.outer z).support) {q : Site} (hq : ‖q-p‖ ≤ (width m:ℝ))
    {d : Fin e.val.val.length → ℕ}
    (hd : ∀ l, 0 < d l) (hu : ∀ l, (d l:ℝ) ≤ 2*ρ.val*(s).val*width L) :
    Clear (fun u : Option (Fin e.val.val.length) =>
        u.elim z₀ (center 0 L ∘ point q s ∘ e.val.val.outer))
      (fun u => u.elim W d) Finset.univ :=
  h.terminal z e (fun _ => (h.plan.zone n le_rfl).nominal hq L _) hd hu

theorem parent (z : κ) (e : (b.outer z).support) {a : Spacing}
    (ha : (mesh s).val * width m = a.val) (hp : ‖p‖ ≤ (width m:ℝ))
    {d : Fin e.val.val.length → ℕ}
    (hd : ∀ l, 0 < d l) (hu : ∀ l, (d l:ℝ) ≤ 2*ρ.val*(s).val*width L) :
    Clear (fun u : Option (Fin e.val.val.length) =>
        u.elim z₀ (center 0 L ∘ center 0 m ∘ Collision.cell a ∘ e.val.val.outer))
      (fun u => u.elim W d) Finset.univ :=
  h.terminal z e (fun _ => (h.plan.zone n le_rfl).coarse ha hp L _) hd hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context
