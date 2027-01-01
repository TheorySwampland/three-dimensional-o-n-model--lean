module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Passage

/-! The common disk selects trajectories in any closed
real sector preserved by the two nonlinear operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Metric

variable {M : ℕ} {C b D γ L s r : ℝ} {d : Data E F}
    {start : ℝ → F → E} {advance : ℝ → E → E}
    (p : Curve M C b D γ L s r d start advance)
    {t : ℝ} {P : AddSubgroup E} {Q : AddSubgroup F}


namespace Curve

def input (m : ℕ → Bool) (t : ℝ) := real F (p.path.v m t)

def activity (m : ℕ → Bool) (t : ℝ) (j : ℕ) := real E (p.path.B m t j)

theorem constraint (ht : (t:ℂ) ∈ ball (0:ℂ) s) (m : ℕ → Bool) (hd : Sustains d P Q)
    (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set F))
    (hi : ∀ y ∈ Q, start t y ∈ P) (hl : ∀ x ∈ P, advance t x ∈ P) :
    p.path.v m t ∈ image Q ∧ ∀ j, p.path.B m t j ∈ image P := by
  have h₁ : ∀ y ∈ image Q, p.seed t y ∈ image P := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,hi y hy,(p.seed_form.read t y).symm⟩
  have h₂ : ∀ x ∈ image P, p.step t x ∈ image P := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hl x hx,(p.step_form.read t x).symm⟩
  have hh := sustains hd
  have hz := hh.result h₁ (fun _ => h₂) (image_closed hP) (image_closed hQ)
    (p.path.solves m t ht)
  exact ⟨hz.start,hh.field hz⟩

theorem sector (ht : (t:ℂ) ∈ ball (0:ℂ) s) (m : ℕ → Bool) (hd : Sustains d P Q)
    (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set F))
    (hi : ∀ y ∈ Q, start t y ∈ P) (hl : ∀ x ∈ P, advance t x ∈ P) :
    p.input m t ∈ Q ∧ ∀ j, p.activity m t j ∈ P := by
  obtain ⟨hv,hB⟩ := p.constraint ht m hd hP hQ hi hl
  exact ⟨(image_iff.mp hv).1,fun j => (image_iff.mp (hB j)).1⟩

theorem recover (ht : (t:ℂ) ∈ ball (0:ℂ) s) (m : ℕ → Bool) :
    embed F (p.input m t) = p.path.v m t ∧
      ∀ j, embed E (p.activity m t j) = p.path.B m t j := by
  have ht' : Sustains d ⊤ ⊤ :=
    ⟨fun _ _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ => trivial,
      fun _ _ => trivial⟩
  obtain ⟨hv,hB⟩ := p.constraint ht m ht' isClosed_univ isClosed_univ
    (fun _ _ => trivial) (fun _ _ => trivial)
  have he {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (z : Hull A) (hz : z ∈ image ⊤) :
      embed A (real A z) = z := by
    obtain ⟨x,_,rfl⟩ := hz
    rw [real_embed]
  exact ⟨he _ hv,fun j => he _ (hB j)⟩

end Curve


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
