module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plate.Screen

/-! The local translation charge is the derivative at each mark,
including when the distant vector lies in a charged sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open QFTInfra.CFT
open scoped ContDiff

variable {y : Point 2} {V : Point 2 → Point 2} {χ : Point 2 → ℝ}
    {W : Point 2 → Tensor} {K : Set (Point 2)}


open Flux (Screen component coordinate reconstruct coordinate_derivative)

section
variable {w : Config 2 (n+1)} {i : Fin (n+1)}

omit [CompleteSpace P.E] [CompleteSpace H] in
theorem screen_near (hz : E.Clear t w)
    (hχ : Screen (2*E.b) (w i) (w ∘ i.succAbove) χ) :
    ∀ᶠ y in 𝓝 w, E.Clear t y ∧ Screen (2*E.b) (y i) (y ∘ i.succAbove) χ := by
  have hc : Continuous (fun y : Config 2 (n+1) => (y ∘ i.succAbove,y i)) :=
    (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply i)
  exact ((E.clear_open t _).eventually_mem hz).and (hc.continuousAt.eventually hχ.nearby)

theorem pivot (hz : E.Clear t w)
    (hχ : Screen (2*E.b) (w i) (w ∘ i.succAbove) χ)
    (hs : ∀ y ∈ tsupport χ, 64*‖y‖ < t)
    (η : Fin (n+1) → Mark) (j : Fin 3) (x : H) :
    HasDerivAt (fun r : ℝ => E.mixed t η
      (w + r • (Pi.single i (QFTInfra.CFT.axis j) : Config 2 (n+1))) x)
      (E.action t η w x (weight χ (fun _ => QFTInfra.CFT.axis j))) 0 := by
  let W := weight χ (fun _ => QFTInfra.CFT.axis j)
  refine derivative_dense (f := fun z x => E.mixed t η z x)
    (g := fun q => E.action t η q.1 q.2 W)
    (w := Pi.single i (QFTInfra.CFT.axis j)) (E.dense t)
    (fun _ => (E.mixed _ _ _).continuous) (fun x => ?_) ?_ x
  · exact E.action_continuous η x (weight_continuous hχ.smooth continuous_const)
      (weight_compact hχ.compact _) (E.slope_clear hz hχ hs _)
  filter_upwards [E.screen_near hz hχ] with y hy v hv
  obtain ⟨Λ,h⟩ := hv
  exact h.pivot hy.1 hy.2 hs η j

end

theorem component_deriv (hz : E.Clear t z) (η : Fin n → Mark) (k : Fin n × Fin 3) (x : H) :
    HasDerivAt (fun r : ℝ =>
      E.mixed t η (z + r • (Pi.single k.1 (QFTInfra.CFT.axis k.2) : Config 2 n)) x)
      (Flux.component (fun y => E.mixed t η y x) k z) 0 := by
  cases n with
  | zero => exact k.1.elim0
  | succ n =>
    obtain ⟨χ,hχ,hs⟩ := E.narrow_screen hz k.1
    exact (E.pivot hz hχ hs η k.2 x).differentiableAt.hasDerivAt

theorem component_continuous (hz : E.Clear t z) (η : Fin n → Mark) (k : Fin n × Fin 3) (x : H) :
    ContinuousAt (fun q : Config 2 n × H => Flux.component (fun y => E.mixed t η y q.2) k q.1)
      (z,x) := by
  cases n with
  | zero => exact k.1.elim0
  | succ n =>
    obtain ⟨χ,hχ,hs⟩ := E.narrow_screen hz k.1
    have hh := E.action_continuous η x (weight_continuous hχ.smooth continuous_const)
      (weight_compact hχ.compact _) (E.slope_clear hz hχ hs (fun _ => QFTInfra.CFT.axis k.2))
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (E.screen_near hz hχ)] with p hp
    exact (E.pivot hp.1 hp.2 hs η k.2 p.2).deriv

theorem derivative (hz : E.Clear t z) (η : Fin n → Mark) (x : H) :
    HasFDerivAt (fun y => E.mixed t η y x)
      (∑ k : Fin n × Fin 3, Flux.component (fun y => E.mixed t η y x) k z • coordinate k) z := by
  refine coordinate_derivative (I := Fin n × Fin 3) (E := Config 2 n)
    (D := Flux.component (fun y => E.mixed t η y x))
    (fun i => Pi.single i.1 (QFTInfra.CFT.axis i.2)) coordinate reconstruct (E.clear_open t n)
    (fun i _ h => E.component_deriv h η i x) (fun i y h => ?_) hz
  exact (E.component_continuous h η i x).comp (x := y)
    (f := fun z => (z,x)) (continuous_id.prodMk continuous_const).continuousAt

theorem derivative_continuous (hz : E.Clear t z) (η : Fin n → Mark) (x : H) :
    ContinuousAt (fun q : Config 2 n × H => fderiv ℝ (fun y => E.mixed t η y q.2) q.1)
      (z,x) := by
  have hc : ContinuousAt (fun q : Config 2 n × H =>
      ∑ k : Fin n × Fin 3, Flux.component (fun y => E.mixed t η y q.2) k q.1 • coordinate k) (z,x) :=
    tendsto_finsetSum _ fun i _ => (E.component_continuous hz η i x).smul continuousAt_const
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually
    ((E.clear_open t n).eventually_mem hz)] with p hp
  exact (E.derivative hp η p.2).fderiv

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
