module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Global

/-! Local square proximity to a matched seed gives the marker bound
required to start the physical contraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical MeasureTheory NonGaussian
open Recovery.Letter Recovery.Letter.Restart
open Thermal.Exclusion.Wall.Prediction (Pin)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A I : Type} [Fintype A]
    {L : ℕ} {P Q : Sensor (A × Tag.Bits) 0 L} {H d θ freq : ℝ}
    {ψ : RealTest} {f : I → RealTest} {R : Tag.Vector I → Law A}
    {hR : ∀ a, Continuous fun x => (R x).mass a} {e : Tag.Gain}

theorem admissible (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H)
    (hd0 : 0 ≤ d) (hd : Real.sqrt H * d ≤ θ/2)
    (hP : Tag.Match ν (θ/2) P (Tag.ideal ν ψ f R hR e freq L))
    (ha : Tag.Aligned L Q.read) (hr : Repeated L Q.read) (hs : square P Q ≤ d^2) :
    Admissible ν ψ e freq θ Q := by
  let U := Tag.ideal ν ψ f R hR e freq L
  have hPQ := (P.distance_test Q 0).integrable ν.toMeasure
  have hPU := (P.distance_test U 0).integrable ν.toMeasure
  have htriangle : (∫ σ, Q.distance U 0 σ ∂ν.toMeasure) ≤
      (∫ σ, P.distance Q 0 σ ∂ν.toMeasure) + (∫ σ, P.distance U 0 σ ∂ν.toMeasure) := by
    rw [← integral_add hPQ hPU]
    refine integral_mono ((Q.distance_test U 0).integrable _) (hPQ.add hPU) fun σ => ?_
    simp only [Sensor.distance, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_sub_comm ((P.read σ 0).mass a) ((Q.read σ 0).mass a)]
    exact abs_sub_le _ ((P.read σ 0).mass a) _
  have hnear := add_le_add ((global_le hν hH hp hd0 hs).trans hd) (hP.global 0)
  have hbound := htriangle.trans (hnear.trans_eq (add_halves θ))
  exact ⟨ha, hr, (Tag.ideal_calibrated ν ψ f R hR e freq L).bound hbound 0⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
