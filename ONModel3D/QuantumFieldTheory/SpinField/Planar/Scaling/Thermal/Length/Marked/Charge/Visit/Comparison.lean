module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Visit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Outer

/-! The tip is common to the entire inner window. The denominator
of the terminal estimate is exactly the magnetic reading at the
sink used by both directed visits. The sink may depend on both
radii and the temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit

open Filter NonGaussian Qualification
open StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

variable {α B ρ δ : ℝ}

/-- The directed two-shell bound allows arbitrary fixed box
multipliers for the selected set and the finite remote sink. -/
theorem compare (L K : ℕ) (hd : 0 < δ) (hα : 0 < α) (hB : 0 < B)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C > (0:ℝ), ∃ M : ℕ, ∀ (β : Band) (i j : ℕ), i+M ≤ j →
      Charge.Regular (X β) (1+α) B (2^j) →
      ∀ x ∈ box (K*2^j), (2:ℝ)^j ≤ ‖x‖ → x ≤ 0 →
      Selected (XY.freeState β) x (2^i) L δ →
      ((2:ℝ)^i / 2^j) * A (XY.freeState β) (2^j) * amplitude (XY.freeState β) (2^i) ≤
        C * A (XY.freeState β) (2^i) * NearLeg.width (XY.freeState β) ρ j := by
  obtain ⟨η,b,hη,hb,hl⟩ := Drop.determinant hα hB
  obtain ⟨m,hm⟩ := tip hη L
  obtain ⟨C,hC,hu⟩ := Transfer.background K hα hB hρ hr
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hl.and hu)
  have hf := columnCost_pos L
  refine ⟨4 * columnCost L * C / (δ^2 * b),by positivity,m+n+1,?_⟩
  intro β i j hij hreg x hx hnorm hx' he
  obtain ⟨v,hv,hv',hle⟩ := hm i j (by omega)
  obtain ⟨hl',hu'⟩ := hn j (by omega)
  have hg : 2 * (2:ℕ)^i ≤ 2^j := by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk := hl' β hreg (2^i) hg
  have ht := hu' β hreg x hx v hnorm hv'
  have h := he.estimate (Active.band β) hx' (by positivity) (R := 2^j) (by positivity) hd hb
    (fun z hz hz' hz₀ => hk z v x hx' hz' (hle z hz) hz₀ hv) ht
  simpa only [Nat.cast_pow,Nat.cast_two] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit
