module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Pair

/-! Only products on the two surviving domains must be decoded.
Each side retains its own mask, its old clusters and its packet labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum
open Spherical.Pressure
open Spherical.Projection (Canvas)
open scoped Classical

variable {X Y V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {α : V →L[ℝ] V}
    {J : Type} {P : J → Type} (b : Word.Board c ι α P)
    {G' : Finset Y → Type} [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]
    {c' : Canvas Y} {ι' : W →L[ℝ] ↥(c'.space ℂ G')} {α' : W →L[ℝ] W}
    {J' : Type} {P' : J' → Type} (b' : Word.Board c' ι' α' P')
    {R : Type} [CommRing R] [Algebra ℝ R] (z : Word.Letter G P → R)
    (φ : R →ₗ[ℝ] R →ₗ[ℝ] ℝ)
    {R' : Type} [CommRing R'] [Algebra ℝ R'] (z' : Word.Letter G' P' → R')
    (ψ : R' →ₗ[ℝ] R' →ₗ[ℝ] ℝ)
    {B C L u : ℝ} {j K : ℕ} {x : V}
    {d : Layer.Combine b.layer b'.layer B C L}
    (s : Step d x K j u)
    {p : d.J → R}

set_option maxHeartbeats 1100000 in
theorem decode (hw : ∀ i ∈ s.stage.r.domain, Interpret z (output d x i) (p i))
    (hx : ‖x‖ ≤ B+B) (D E : Portion b.layer)
    (e : s.stage.Choice D.roots) (f : s.stage.Choice E.roots) (y : W)
    (he : ∀ i ∈ b'.layer.G.families (away b'.layer.H b'.layer.S e.occupied),
      ∀ l ∈ b'.layer.G.families (away b'.layer.H b'.layer.S f.occupied),
      φ (residual b z s D p e i) (residual b z s E p f l) =
        ψ (∏ k ∈ i, first b' z' y k) (∏ k ∈ l, first b' z' y k)) :
    s.Decode D E (coupled b z φ) e f y (coupled b' z' ψ) := by
  intro i hi l hl
  exact (coupled_value b z φ (residual_read b z s hw hx D e i)
    (residual_read b z s hw hx E f l)).trans ((congrArg Complex.ofReal (he i hi l hl)).trans
      (coupled_value b' z' ψ (prod (s := i) fun k _ => original b' z' y k)
        (prod (s := l) fun k _ => original b' z' y k)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
