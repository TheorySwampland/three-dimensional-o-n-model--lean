module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Width

/-! Comparison of all sufficiently fine dyadic widths. The adjoint of
the positive approximation uses the adjoint signed leg on the same board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Board read size sample rescale Family)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (Resolution)
open Detection.Positive.Axial (conjugate)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ : P.Charge}
    {a e s : ℝ} {x : Resolution P} {D : P.E →L[ℝ] P.E} {C : ℝ → Frame P l}

/-- A measured reading, including its normalization. The test on the
right is imposed on the signed operator before positive approximation. -/
def Measured (C : ℝ → Frame P l) (x : Resolution P) (D : P.E →L[ℝ] P.E)
    (s : ℝ) (K : Board.Patch N a) : Prop :=
  ∃ (b : Board l N a) (F : b.Action) (J : Board.Patch N a)
    (T : ∀ i, Detection.Positive.Square.Map (size a (N i))) (hs : 0 ≤ s),
      (∀ i, K i = (J i).scaled hs) ∧ b.Fitted J T F ∧ b.Resolves F x D ∧ PlaneTest C b F x D

theorem measured_adj {b : Board l N a} {K : Board.Patch N a}
    {T : ∀ i, Detection.Positive.Square.Map (size a (N i))}
    {J : Board.Patch N a} (hs : 0 ≤ s) (h : ∀ i, K i = (J i).scaled hs)
    (hf : b.Fitted J T b.signed) (hr : b.Resolves (b.conjugate b.signed) x D)
    (ht : PlaneTest C b (b.conjugate b.signed) x D) :
    Measured C x D s (Board.adj K) := by
  refine ⟨b,_,_,_,hs,?_,hf.dual,hr,ht⟩
  intro i
  rw [Board.adj,h]
  rfl

theorem Measured.matches {K : Board.Patch N e} {J : Board.Patch N a}
    (he : e = a / 2) (hn : Tendsto N l atTop) (ha : 0 < a)
    (hd : 0 ≤ P.bottom χ) (hx : P.project χ (x.state 0) = x.state 0)
    (hf : Measured C x D s K) (hg : Measured C x D s J) :
    Matches P χ l N (fun i => read _ (K i)) (fun i => read _ (J i))
      a ‖(rescale s x).state 0‖ := by
  subst e
  obtain ⟨b,F,K₀,T,hs,hk,hb,h₁,h₁'⟩ := hf
  obtain ⟨c,G,J₀,U,_,hj,hc,h₂,h₂'⟩ := hg
  rw [funext hk,funext hj]
  exact aligned_neighbor hn ha hd hx hs hb hc h₁ h₂ h₁' h₂'

theorem unit_width : Detection.Positive.Axial.width = width 1 := by
  funext j
  rw [Detection.Positive.Axial.width,width,one_mul,one_div,inv_pow]

theorem matches_adj {K : Family N Detection.Positive.Axial.width}
    (hn : Tendsto N l atTop) (hd : 0 ≤ P.bottom χ)
    (hx : P.project χ (x.state 0) = x.state 0)
    (h : ∀ᶠ j in atTop, Measured C x D s (Board.adj (K j))) :
    ∀ᶠ j in atTop, Matches P χ l N (sample (conjugate K) (j+1)) (sample (conjugate K) j)
      (Detection.Positive.Axial.width j) ‖(rescale s x).state 0‖ := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h,h] with j hf hg
  refine Measured.matches ?_ hn (Detection.Positive.Axial.width_pos j) hd hx hf hg
  rw [unit_width,width_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
