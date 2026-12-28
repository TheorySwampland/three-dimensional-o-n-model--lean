module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Visit.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Inner

/-! The two-shell estimate uses only the outer ordinary record and
the inner charge record. The selected window and the finite sink
may be chosen afresh for each pair of radii on each temperature row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer

open NonGaussian Qualification
open StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)

variable {α B ρ : ℝ}

theorem visit (hα : 0 < α) (hα' : α < 1) (hρ : 3-α < ρ) (hr : ρ < 3) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∃ M : ℕ, ∀ (β : Band) (i j : ℕ), i+M ≤ j →
      Charge.Regular (X β) (1+α) B (2^j) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) ((2:ℝ)^ρ) (2^i) →
      ((2:ℝ)^i / 2^j) * A (XY.freeState β) (2^j) * amplitude (XY.freeState β) (2^i) ≤
        C * A (XY.freeState β) (2^i) * NearLeg.width (XY.freeState β) ρ j := by
  obtain ⟨L,δ,hd,N,hn⟩ := Transfer.inner hα hα' hρ hr hB
  obtain ⟨C,hC,M,hm⟩ := Visit.compare L 20 hd hα hB (by linarith only [hα',hρ] : 0 ≤ ρ) hr
  refine ⟨C,hC,max N M,?_⟩
  intro β i j hij hX hq
  obtain ⟨x,hx,hx',hp,he⟩ := hn β i j (by omega) hX hq
  exact hm β i j (by omega) hX x hx hx' hp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer
