module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Decode

/-! Keep the accumulated graph on each side in the same algebra.
Each decoded coordinate of the new layer still uses its own support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum
open Spherical.Pressure
open Spherical.Projection (Canvas)
open scoped Classical

variable {R : Type} [CommRing R] [Algebra ℝ R] (φ : R →ₗ[ℝ] R →ₗ[ℝ] ℝ)

def load (a v : R) : R →ₗ[ℝ] R →ₗ[ℝ] ℝ :=
  ((φ.comp (LinearMap.mul ℝ _ a)).flip.comp (LinearMap.mul ℝ _ v)).flip

theorem load_apply (a v t w : R) : load φ a v t w = φ (a*t) (v*w) := rfl

theorem load_one : load φ 1 1 = φ := by
  exact LinearMap.ext fun x => LinearMap.ext fun y => by rw [load_apply,one_mul,one_mul]

variable {X Y V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {α : V →L[ℝ] V}
    {J : Type} {P : J → Type} (b : Word.Board c ι α P)
    {G' : Finset Y → Type} [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]
    {c' : Canvas Y} {ι' : W →L[ℝ] ↥(c'.space ℂ G')} {α' : W →L[ℝ] W}
    {J' : Type} {P' : J' → Type} (b' : Word.Board c' ι' α' P')
    (z : Word.Letter G P → R) (z' : Word.Letter G' P' → R)
    {B C L u : ℝ} {j K : ℕ} {x : V}
    {d : Layer.Combine b.layer b'.layer B C L}
    (s : Step d x K j u) {p : d.J → R} {y : W}

def carry (D : Portion b.layer) (p : d.J → R) (e : s.stage.Choice D.roots) :=
  held s.stage D.domain (d.scalar.a x) (first b z x) p e

variable (hy : ∀ i ∈ b'.layer.S, s.stage.r.result p i = first b' z' y i)
include hy

theorem residual_eq (D : Portion b.layer) (e : s.stage.Choice D.roots)
    {t : Finset (Finset Y)}
    (ht : t ∈ b'.layer.G.families (away b'.layer.H b'.layer.S e.occupied)) :
    residual b z s D p e t = carry b b' z s D p e * ∏ i ∈ t, first b' z' y i := by
  exact congrArg (carry b b' z s D p e * ·) (prod_congr rfl fun i hi =>
    hy i (mem_filter.mp ((b'.layer.G.mem_families.mp ht).1 hi)).1)

set_option maxHeartbeats 1100000 in
theorem advance (hw : ∀ i ∈ s.stage.r.domain, Interpret z (output d x i) (p i))
    (hx : ‖x‖ ≤ B+B) (D E : Portion b.layer)
    (e : s.stage.Choice D.roots) (f : s.stage.Choice E.roots) (a v : R) :
    s.Decode D E (coupled b z (load φ a v)) e f y
      (coupled b' z' (load φ (a*carry b b' z s D p e) (v*carry b b' z s E p f))) := by
  refine decode b b' z _ z' _ s hw hx D E e f y ?_
  intro i hi t ht
  rw [residual_eq b b' z z' s hy D e hi,residual_eq b b' z z' s hy E f ht,
    load_apply,load_apply,mul_assoc a,mul_assoc v]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
