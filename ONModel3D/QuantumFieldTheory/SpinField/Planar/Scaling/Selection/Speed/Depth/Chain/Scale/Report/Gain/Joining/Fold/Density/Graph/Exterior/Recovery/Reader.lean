module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Pattern
import Mathlib.Tactic.Positivity

/-! A physical exterior reader includes its center and its true measurement certificate. It can be tested at any weaker price while keeping its functional and geometry fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Finset Network Critical WordJet
open Network.Flow (Frame Wide Tuning Fit Sphere)
open Network.Flow.Mark (Space Book)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Reconcile.Endpoint (length)
open Meet (window depth PositiveScale)
open QFTInfra.Foundation (Point radius)
open Real (exp)
open scoped Classical Topology

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ} {o : F.Tables} {u : Wide} {b : Book κ}
    {s j k m B : ℕ} {C : ℝ} {x : X}

set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

structure Reader (w : ℕ → ℝ) (b : Book κ) (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    (s j k m B : ℕ) (C : ℝ) (x : X) where
  L : Space Direction →ₗ[Direction] Direction
  one : L 1 = 1
  t₀ : F.Tone
  z : Point 2
  A : ℝ
  span : (((1+F.long)*(B+1):ℕ):ℝ) * window w s ≤ A
  center : radius (z - Limb.origin t₀) ≤ exp A
  P : ℕ
  count : 2 * length F ≤ P
  m' : ℕ
  order : m ≤ m'
  ε : ℝ
  q : Point 2
  d : ℝ
  Z : ℝ
  price : C*A ≤ Z
  applied : Measure.Applied w b L o u R p s x k m' t₀ ε j q d Z P

def Reader.relax (a : Reader w b o u R p s j k m B C x)
    {r : ℕ} {C' : ℝ} (hr : r ≤ m) (hc : C' ≤ C) (hs : 0 ≤ window w s) :
    Reader w b o u R p s j k r B C' x :=
  ⟨a.L,a.one,a.t₀,a.z,a.A,a.span,a.center,a.P,a.count,a.m',hr.trans a.order,
    a.ε,a.q,a.d,a.Z,(mul_le_mul_of_nonneg_right hc
      ((mul_nonneg (Nat.cast_nonneg _) hs).trans a.span)).trans a.price,a.applied⟩

def Available (l : Filter ℕ) (w : ℕ → ℝ) (b : Book κ) (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone)) : Prop :=
  ∀ k m B : ℕ, ∀ C ≥ (1:ℝ), ∀ᶠ d in atTop, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
    Nonempty (Reader w b o u R p s (depth w d s) k m B C x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
