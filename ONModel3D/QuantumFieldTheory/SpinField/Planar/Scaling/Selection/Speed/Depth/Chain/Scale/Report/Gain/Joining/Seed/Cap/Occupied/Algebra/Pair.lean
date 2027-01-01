module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Decode
import Mathlib.Tactic.Linarith

/-! Evaluate the second graph against the retained first graph.
Real interpretation of each label suffices for both orders of visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum
open Spherical.Pressure Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {X V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Spherical.Projection.Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {α : V →L[ℝ] V}
    {J : Type} {P : J → Type} (b : Word.Board c ι α P)
    {R : Type} [CommRing R] [Algebra ℝ R] (z : Word.Letter G P → R)
    (φ : R →ₗ[ℝ] R →ₗ[ℝ] ℝ)
    {h : Layer W} {B C L u : ℝ} {j K : ℕ} {x : V}
    {d : Layer.Combine b.layer h B C L}
    (s : Step d x K j u)
    {p : d.J → R} (hw : ∀ i ∈ s.stage.r.domain, Interpret z (output d x i) (p i))

def coupled : Pair b.layer :=
  joint fun m n => (φ (m.map z).prod (n.map z).prod : ℂ)

theorem coupled_value {f g : b.layer.A} {a v : R}
    (hf : Interpret z f a) (hg : Interpret z g v) :
    coupled b z φ f g = (φ a v : ℂ) :=
  hf.pair hg φ (fun _ _ => rfl)

theorem measured_input (hx : ‖x‖ ≤ B+B) :
    input d x = fun i => (d.scalar.a x i:ℂ) :=
  d.scalar.restriction x (hx.trans (by linarith only [d.scalar.radius]))

local notation "r₀" => d.scalar.a x
local notation "Y₀" => first b z x

def offered (D : Portion b.layer) (p : d.J → R) (φ : R →ₗ[ℝ] ℝ) :=
  ∀ Z ⊆ atoms b.layer.G b.layer.S, Attached s.stage.link (s.stage.near D.roots) Z →
    Exchanges (blocks s.stage.F) (s.stage.live D.roots Z)
      (component b.layer.G b.layer.S (r₀) (Y₀)) (s.stage.r.original p)
      (φ.comp (LinearMap.mul ℝ _ (component b.layer.G b.layer.S (r₀)
        (suppress D.domain (Y₀)) Z)))

def residual (D : Portion b.layer) (p : d.J → R)
    (e : s.stage.Choice D.roots) (t : Finset (Finset h.X)) :=
  held s.stage D.domain (r₀) (Y₀) p e * ∏ i ∈ t, s.stage.r.result p i

include hw

theorem residual_read (hx : ‖x‖ ≤ B+B) (D : Portion b.layer)
    (e : s.stage.Choice D.roots) (t : Finset (Finset h.X)) :
    Interpret z (s.fixed D e * ∏ i ∈ t, d.r.result (output d x) i)
      (residual b z s D p e t) := by
  rw [← s.result]
  exact delivered s.stage (measured_input b hx) (fun i _ => original b z x i)
    hw D.domain e t

theorem visit_left (hx : ‖x‖ ≤ B+B) (D : Portion b.layer) (t : Finset (Finset X))
    (he : offered b z s D p (φ.flip (∏ i ∈ t, (Y₀) i))) :
    s.Swap D (coupled b z φ) (∏ i ∈ t, b.layer.graph x i) :=
  ready s.stage (measured_input b hx) (fun i _ => original b z x i) hw
    (joint_left (ψ := φ) (z := z) (w := z) (fun _ _ => rfl)
      (prod (s := t) fun i _ => original b z x i)) he

theorem visit_right (hx : ‖x‖ ≤ B+B) (D E : Portion b.layer)
    (e : s.stage.Choice D.roots) (t : Finset (Finset h.X))
    (he : offered b z s E p (φ (residual b z s D p e t))) :
    s.Swap E (coupled b z φ).flip (s.fixed D e * ∏ i ∈ t, d.r.result (output d x) i) :=
  ready s.stage (measured_input b hx) (fun i _ => original b z x i) hw
    (joint_right (ψ := φ) (z := z) (w := z) (fun _ _ => rfl)
      (residual_read b z s hw hx D e t)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
