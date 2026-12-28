module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Path
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Continue the scalar power on the ordered Euclidean line to the
full real-time approach. This argument does not use dilation or
covariance of the higher Wightman functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

open Critical Filter Set Complex QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open Projection.Inversion (plane)
open scoped Topology

variable {X : Config 2 2} {ε Δ c : ℝ}

private theorem continue_real {G H : ℂ → ℂ} (he : 0 < ε)
    (hG : DifferentiableOn ℂ G (domain X ε)) (hH : DifferentiableOn ℂ H (domain X ε))
    (hl : ∀ t : ℝ, (t : ℂ) ∈ domain X ε → G t = H t) : G (-I) = H (-I) := by
  have ho := domain_open X ε
  refine (hG.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (hH.analyticOnNhd ho) (domain_convex X ε).isPreconnected (domain_zero X he) ?_
    (domain_end X he)
  have ht : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact eventually_mem_nhdsWithin.mono fun t ht => ofReal_ne_zero.mpr (ne_of_gt ht)
  intro hn
  obtain ⟨t, hne, hi⟩ := ((ht.eventually hn).and ((ht.mono_right nhdsWithin_le_nhds).eventually_mem
    (ho.mem_nhds (domain_zero X he)))).exists
  exact hne (hl t hi)

/-- The boundary value is fixed by the separated two-point kernel alone. -/
theorem formula {F : ComplexConfig 2 2 → ℂ} {K : Config 2 2 → ℝ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 2))
    (hs : EqOn (fun X => F (wickRotate X)) (fun X => (K X : ℂ)) (orderedPositiveTimeRegion 2 2))
    (hp : ∀ x y : Point 2, x ≠ y → K ![x, y] = c * Collision.powerKernel Δ x y)
    (X : Config 2 2) (he : 0 < ε) :
    F (approach X direction ε) = kernel Δ c ε (X 0) (X 1) := by
  let G := F ∘ path X ε
  let H : ℂ → ℂ := fun z =>
    wave Δ c ‖plane (X 0 - X 1)‖ ((ε : ℂ) + z * ((X 1 0 - X 0 0 : ℝ) : ℂ))
  have hG : DifferentiableOn ℂ G (domain X ε) :=
    hF.comp (path_diff X ε).differentiableOn fun _ hz => path_forward hz
  have hH : DifferentiableOn ℂ H (domain X ε) := by
    intro z hz
    have hf : DifferentiableAt ℂ (fun w : ℂ =>
        (ε : ℂ) + w * ((X 1 0 - X 0 0 : ℝ) : ℂ)) z := by fun_prop
    exact ((wave_diff (s := (ε : ℂ) + z * ((X 1 0 - X 0 0 : ℝ) : ℂ))
      (by simpa using hz.2) Δ c ‖plane (X 0 - X 1)‖).comp z hf).differentiableWithinAt
  have hl (t : ℝ) (ht : (t : ℂ) ∈ domain X ε) : G t = H t := by
    have ho : slice X ε t ∈ orderedPositiveTimeRegion 2 2 := slice_ordered ht
    have hn : slice X ε t 0 ≠ slice X ε t 1 := fun he =>
      ((ho 0).2 1 (by decide)).ne (congrFun he 0)
    have hx : slice X ε t = ![slice X ε t 0, slice X ε t 1] := by
      funext i
      fin_cases i <;> rfl
    have heq := hs ho
    dsimp only at heq
    have hk : K (slice X ε t) = c * Collision.powerKernel Δ (slice X ε t 0) (slice X ε t 1) :=
      (congrArg K hx).trans (hp _ _ hn)
    have hw := wave_real (show 0 < ε + t * (X 1 0 - X 0 0) from ht.2)
      Δ c ‖plane (X 0 - X 1)‖
    rw [ofReal_add, ofReal_mul] at hw
    unfold G H
    rw [Function.comp_apply, path_wick, heq, hk, slice_power, hw]
  have hend := continue_real he hG hH hl
  dsimp [G, H] at hend
  rw [path_end] at hend
  rw [hend, kernel]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
