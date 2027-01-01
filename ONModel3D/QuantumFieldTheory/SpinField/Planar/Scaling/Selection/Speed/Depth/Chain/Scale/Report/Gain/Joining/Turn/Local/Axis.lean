module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.CoordinateSector

/-! Transfer the moving support condition through the complex fixed point on one real slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Filter Acceleration
open scoped Topology
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ}
    {d : Data E W} {init : W → E} {step : ℕ → E → E}
    {P : ℕ → AddSubgroup E} {Q : ℕ → AddSubgroup W} {x : State E W}

open Acceleration.Scalar Metric

variable {M : ℕ} {C b D γ L s r t : ℝ}
    {start : ℝ → W → E} {advance : ℝ → E → E}

theorem Moving.curve (h : Moving d N P Q)
    (p : Curve M C b D γ L s r d start advance)
    (ht : (t:ℂ) ∈ ball (0:ℂ) s)
    (hP : ∀ j ≤ N, IsClosed (P j : Set E)) (hQ : ∀ j ≤ N, IsClosed (Q j : Set W))
    (hi : ∀ y ∈ Q 0, start t y ∈ P 0)
    (hl : ∀ j < N, ∀ x ∈ P j, advance t x ∈ P (j+1)) :
    p.input (stop N) t ∈ Q 0 ∧ ∀ j ≤ N, p.activity (stop N) t j ∈ P j := by
  have h₁ : ∀ y ∈ image (Q 0), p.seed t y ∈ image (P 0) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,hi y hy,(p.seed_form.read t y).symm⟩
  have h₂ : ∀ j < N, ∀ x ∈ image (P j), p.step t x ∈ image (P (j+1)) := by
    rintro j hj _ ⟨x,hx,rfl⟩
    exact ⟨_,hl j hj x hx,(p.step_form.read t x).symm⟩
  have hh := h.complex
  have hz := hh.result (step := fun _ => p.step t) h₁ h₂
    (fun j hj => image_closed (hP j hj)) (fun j hj => image_closed (hQ j hj))
    (p.path.solves (stop N) t ht)
  exact ⟨(image_iff.mp hz.start).1,fun j hj => (image_iff.mp (hh.field hz j hj)).1⟩

theorem Moving.coordinate {ι : Type} {seed : ι → ℝ → W → E}
    (h : Moving d N P Q) (p : Scalar.Common M C b D γ L s r d seed advance)
    (ht : (t:ℂ) ∈ ball (0:ℂ) s)
    (hP : ∀ j ≤ N, IsClosed (P j : Set E)) (hQ : ∀ j ≤ N, IsClosed (Q j : Set W))
    (i : ι) (hi : ∀ y ∈ Q 0, seed i t y ∈ P 0)
    (hl : ∀ j < N, ∀ x ∈ P j, advance t x ∈ P (j+1)) :
    p.input (stop N) t i ∈ Q 0 ∧ ∀ j ≤ N, p.activity (stop N) t i j ∈ P j :=
  (h.atIndex i).curve p.curve ht
    (fun j hj => atIndex_closed i (hP j hj)) (fun j hj => atIndex_closed i (hQ j hj))
    (atIndex_parallel i hi)
    (fun j hj => atIndex_parallel (f := fun _ : ι => advance) i (hl j hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
