module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Occupied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Stretch.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Interior

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Interior

/-! Apply the thermal operator estimate on the long column and pay for both short ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Filter Matrix UniqueCFT.Entropy
open Equator.Loop.Time.Lower
open Equator.Loop.Time.Light.Slab
open Average.Defect (Layout)
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048


open Duality (probes probes_fit probes_cancellation)
open Duality.Aperture (Face lengths)

namespace Aperture

variable (β : Length.Band)
variable {g : Layout} {J s₀ C M m n H : ℕ} {K : ℕ → ℝ} {ρ : ℝ}
    {B E : Finset Sweep.Site}

/-- Cost of the occupied long column, with the same short-column weight
as in the exterior trace comparison. -/
theorem inside_bound (fit : g.Fits J K s₀ C M ρ m B E) (hJ : 0 < J)
    (hb : Strip.Inner.Bound β n H m g.T g.d g.h g.D g.F g.R')
    (R : Plate.Probe n) (hB : R.sites ⊆ B) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (hp : Cancellation m H p) (a c : ℕ+) (w : Matrix (Face g n) (Face g n) ℝ) :
    ‖inside β g a c n w R p m‖^2 ≤
      (Strip.Stretch.Single.value β g.d a g.b₀ c g.b g.gap n w)^2 *
      Real.exp (((g.h:ℝ)+1) * (g.T.val * (2 * (g.d.val:ℝ) * Strip.Flat.pressure β)) - 600*m) := by
  obtain ⟨he,hl,hL,h₁,h₂⟩ := lengths fit
  let c₀ := Real.exp (((g.h:ℝ)+1) * (g.T.val * (2 * (g.d.val:ℝ) * Strip.Flat.pressure β)) - 600*m)
  have hc : 0 ≤ c₀ := (Real.exp_pos _).le
  have hs := Defect.Stretch.stretch β n g.T g.d g.u g.h (g.b₀.val/2) he g.b₀ hl
    (Duality.Thread.label g.d g.b g.k n h₂) (Duality.Thread.price w) (probes g R p) hc
    (hb _ _ (probes_fit fit hJ R p hB) (probes_cancellation g R hp))
  refine ((occupied β fit hJ R hB p hp a c w he h₁ h₂).trans hs).trans ?_
  rw [mul_comm c₀, fit.gap_odd]
  exact mul_le_mul_of_nonneg_right (short β g.d a g.b₀ c g.b g.k n w hL h₁ h₂) hc

end Aperture


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
