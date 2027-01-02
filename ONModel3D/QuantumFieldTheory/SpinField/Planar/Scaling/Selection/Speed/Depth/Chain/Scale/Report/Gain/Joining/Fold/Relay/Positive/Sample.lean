module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Mark

/-! All colors and all points of the terminal book use a single
calibration experiment on each mark. The two radii are aligned with
the exact displaced child and its true unshifted parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference Finset Real PowerSeries WordJet
open TreeJet (table Baseline)
open Exchange.Lift (read at_site)
open QFTInfra.Foundation (Point radius)
open Restore.Terminal (parent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N n₀ j k s : ℕ} {ρ τ r R : Spacing} {p : Site}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}

local notation "v" => parent m r
local notation "d" => Layout.diameter (inner ρ) τ r
local notation "D" => Layout.diameter ρ τ r
local notation "S" => box (Survey.extentBox m j)
local notation "t" => (-(j:ℤ))

theorem Ready.layer (hr : Ready m j n₀ τ ρ r) (h : Layout.Zone m N j p R ρ τ r)
    (hp : ‖p‖ ≤ width m) {y : Point 2} (hy : radius y ≤ 4) :
    Layer m N j d D (Layout.point p r y) :=
  ⟨h.foot hy,(hr.location hp hy 0).place,separated ρ τ r,
    (Nat.floor_le_of_le (mul_le_of_le_one_left
      (Nat.cast_nonneg (Layout.height τ r)) h.unit_le)).trans hr.child.upper⟩

def Samples (hr : Ready m j n₀ τ ρ r) (hp : ‖p‖ ≤ width m)
    (hc : Meet.Mixing.Interior K) (hb : Baseline U s t) (x : X)
    (lab : Fin 2 → A → ℝ) (q : Exchange.Projection.Bounds k) : Prop :=
  ∀ {y : Point 2} (hy : radius y ≤ 4) (i : Fin 2),
    let z := hr.location hp hy i
    let a := Layout.mark p τ r y i
    let b := Layout.mark 0 τ v y i
    Trials (Scale m j r) q (table hb S x) (z.place.read hc)
      (Expense.pointKernel A ⟨a.1,z.place.point⟩)
      (TreeJet.Entry.sample K (0,{b.1}) (z.actual hc).letter.within)
      ↑(TreeJet.Layout.outer m j d a.1)
      (read lab (divisor lab U s t x a.2.1) i)
      (at_site b.1 (read lab (divisor lab U s (t+1) x b.2.1) i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
