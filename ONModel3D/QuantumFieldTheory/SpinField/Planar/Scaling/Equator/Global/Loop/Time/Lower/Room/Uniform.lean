module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One lattice constant controls every normalized rail width at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open Arm.Slot.Step.Jump
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped Pointwise

open MeasureTheory Metric PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Isolated (ExteriorFinite)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D w h K : ℝ} {X Y B C : Set ℂ}


theorem uniform [TopologicalSpace.SeparableSpace H] (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N))
    (ho : Notch.Outer (planeNet N))
    (hp : Pairs Ω (planeNet N) t V) (he : Enlargement Ω (planeNet N) t V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, CircleCover (planeNet N) (exp s) → ∀ w : ℝ, 0 < w →
      let M := planeNet (Scale.units N s)
      chargeAt Ω (M (above 0)).commutant (M (rectangle (-(w/2)) (w/2) (w/2))).commutant
        (M (rectangle (-(w/16)) (w/16) (w/256))) ≤ ENNReal.ofReal K := by
  obtain ⟨K,hK,hk⟩ := Light.one_large hν (show (0:ℝ) < 1/16 by norm_num)
    (show (0:ℝ) < 1/256 by norm_num) (show (1:ℝ)/16 < 1/4 by norm_num)
    (show (1:ℝ)/256 < 1/4 by norm_num)
  refine ⟨K,hK,fun s hs w hw => ?_⟩
  have ht' : Tendsto (fun i => t i + s) U atTop :=
    tendsto_atTop_add_const_right (U : Filter ℕ) s ht
  have h₀ : 0 < w/4 := by positivity
  have h₁ : w/4 < w/2 := by linarith only [hw]
  apply charge hν ht' hV hΩ (Scale.planar hm s) (Scale.rigid hr s) (Scale.circle hs)
    (Scale.outer ho s) (hp.shift s) (he.shift s) (by linarith only [hw])
    (by linarith only [hw]) h₀ h₀ h₁ h₁
  have hw' : Tendsto (fun r : ℝ => r*w) atTop atTop := tendsto_id.atTop_mul_const hw
  filter_upwards [hw'.eventually hk] with r hr'
  simpa only [mul_assoc,div_eq_mul_inv,one_mul] using hr'

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
