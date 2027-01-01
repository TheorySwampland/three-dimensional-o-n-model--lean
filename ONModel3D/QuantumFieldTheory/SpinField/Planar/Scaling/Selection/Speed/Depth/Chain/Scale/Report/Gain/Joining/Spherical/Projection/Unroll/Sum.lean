module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Signal
import Mathlib.Tactic.Ring

/-! The unforced balance can be supplied as a single finite sum.
Subtracting successive partial sums recovers the intermediate scalar
readings needed in the triangular feedback identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High
open Critical
open Filter
open scoped Classical Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Network.Flow.Slot (Mass)
open Finset

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {D : Module.End ℝ (κ → ℝ)}

theorem sum_account (X : Supply κ Q Δ p d u η) (v : Table.Map X.F.Tone)
    (y : Mass X.F u) (b : Slot.Line (κ → ℝ))
    (a z : ℝ) (f : ℕ → ℕ → (κ → ℝ) →ₗ[ℝ] ℝ)
    (P : ℕ → (κ → ℝ) →L[ℝ] G) (L : G →ₗ[ℝ] ℝ)
    (hd : ∀ y, (X.gram v)⁻¹ʳ y = D y)
    (hv : a = z + ∑ i ∈ range m, f i 0 (D (source X v y b i)))
    (hf : ∀ k < m, ∀ i < k, ∀ u, f i (k-1-i) u =
      f i (k-i) u + f k 0 (D (rear X v (k-1-i) u)))
    (hp : ∀ i < m, ∀ u, L (template X P (m-1-i) u) = f i (m-1-i) u) :
    a = z + L (Stream.emit X P v m (y,b)) := by
  let w (j : ℕ) := a - ∑ i ∈ range j, f i 0 (D (source X v y b i))
  have hs (i : ℕ) (_ : i < m) :
      w i = w (i+1) + f i 0 (D (source X v y b i)) := by
    simp only [w,sum_range_succ]
    ring
  have hz : w 0 = a := by simp only [w,range_zero,sum_empty,sub_zero]
  have he : w m = z := by unfold w; rw [hv,add_sub_cancel_right]
  exact hz.symm.trans ((account X v y b f w P L hd hs hf hp).trans (congrArg (· + _) he))

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
