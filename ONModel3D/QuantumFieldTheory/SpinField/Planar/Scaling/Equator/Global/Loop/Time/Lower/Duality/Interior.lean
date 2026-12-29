module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Occupied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch

/-! Remove the marked middle strip and close the two remaining real end caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix UniqueCFT.Entropy
open Average.Defect (Layout)
open Light.Slab
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace Aperture

variable {g : Layout} {J s₀ C M m n H : ℕ} {K : ℕ → ℝ} {ρ : ℝ}
    {B E : Finset Sweep.Site}

private theorem lengths (fit : g.Fits J K s₀ C M ρ m B E) :
    g.u.val = g.b₀.val/2+(g.h+1)+g.b₀.val/2 ∧ g.b₀.val = 2*(g.b₀.val/2) ∧
    0 < g.L ∧ g.k+g.b+g.k+1 = 2*g.L ∧
    g.T.val = g.k+g.b+g.k+1+(g.k+g.b+g.k+1)+(g.k+g.b+g.k+1+(g.k+g.b+g.k+1)) := by
  have h₁ := fit.height_split
  have h₂ := fit.short_alignment
  have h₃ := fit.gap_odd
  have h₄ := fit.time_split
  have h₅ := fit.period
  omega

/-- Cost of the occupied long column, with the same short-column weight
as in the exterior trace comparison. -/
theorem inside_bound (fit : g.Fits J K s₀ C M ρ m B E) (hJ : 0 < J)
    (hb : Inner.Bound n H m g.T g.d g.h g.D g.F g.R')
    (R : Plate.Probe n) (hB : R.sites ⊆ B) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (hp : Cancellation m H p) (a c : ℕ+) (w : Matrix (Face g n) (Face g n) ℝ) :
    ‖inside g a c n w R p m‖^2 ≤
      (Recovery.Plane.Pressure.Thermal.Stretch.Single.value g.d a g.b₀ c g.b g.gap n w)^2 *
      Real.exp (((g.h:ℝ)+1) * (g.T.val * (2 * (g.d.val:ℝ) * Flat.pressure)) - 600*m) := by
  obtain ⟨he,hl,hL,h₁,h₂⟩ := lengths fit
  let c₀ := Real.exp (((g.h:ℝ)+1) * (g.T.val * (2 * (g.d.val:ℝ) * Flat.pressure)) - 600*m)
  have hc : 0 ≤ c₀ := (Real.exp_pos _).le
  have hs := Inner.stretch n g.T g.d g.u g.h (g.b₀.val/2) he g.b₀ hl
    (Thread.label g.d g.b g.k n h₂) (Thread.price w) (probes g R p) hc
    (hb _ _ (probes_fit fit hJ R p hB) (probes_cancellation g R hp))
  refine ((occupied fit hJ R hB p hp a c w he h₁ h₂).trans hs).trans ?_
  rw [mul_comm c₀, fit.gap_odd]
  exact mul_le_mul_of_nonneg_right (short g.d a g.b₀ c g.b g.k n w hL h₁ h₂) hc

end Aperture

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
