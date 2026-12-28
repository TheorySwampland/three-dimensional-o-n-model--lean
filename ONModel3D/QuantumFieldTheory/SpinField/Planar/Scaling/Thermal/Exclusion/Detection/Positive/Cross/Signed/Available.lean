module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Coherence

/-! Only a linear span condition before projection is needed. The
same family of unprojected vectors can be used for all charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (SimpleBottom PositivePlane)
open Selection.Threshold (Fiber)
open Delete.Exterior (Measured measured_adj)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
  {C : ℝ → Frame P l} {χ ψ : P.Charge} {R : Requirement P l N}
  {A : Data C χ ψ R} {s : ℝ} {K : Family N Axial.width}

def Available (C : ℝ → Frame P l) (χ ψ : P.Charge) (R : Requirement P l N) : Prop :=
  P.ground χ ∈ (Submodule.span ℝ {v : P.E | ∃ A : Data C χ ψ R,
    A.x.state 0 = P.project χ v}).topologicalClosure

theorem available {S : Set P.E} (hs : P.ground χ ∈ (Submodule.span ℝ S).topologicalClosure)
    (h : ∀ v ∈ S, ∃ A : Data C χ ψ R, A.x.state 0 = P.project χ v) :
    Available C χ ψ R :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (fun _ hv => h _ hv)) hs

theorem Available.witness (h : Available C χ ψ R) :
    ∃ A : Data C χ ψ R, ⟪A.x.state 0,P.ground χ⟫_ℝ ≠ 0 := by
  obtain ⟨v,⟨A,hA⟩,hv⟩ := detects h
  exact ⟨A,by rwa [hA]⟩

theorem Retained.measured (h : Retained A s K) :
    ∀ᶠ j in atTop, Measured C A.x A.D s (K j) ∧ Measured C A.y A.E s (Board.adj (K j)) := by
  filter_upwards [h] with j hj
  obtain ⟨J,hs,⟨b,T,hx,hy,hr,hf,_⟩,he⟩ := hj
  exact ⟨⟨b,_,_,_,hs,he,hf,hx,hr.forward⟩,measured_adj hs he hf hy hr.back⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed
end
