module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Family

/-! The stationary family is required to realize the field law
only on the zero set and only near the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field (Model)
open Recovery.Letter
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw normalizedKernel)
open scoped Classical Topology

namespace Restart

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)] {v : Model Q Δ m (A × Tag.Bits)}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Reference.Source} {T : X → Reference.Table (A × Tag.Bits)}
    {k : X → Kernel 2} {D' : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {Z : Detector (A × Tag.Bits) X}
    {W : Type} [NormedAddCommGroup W] {f₀ : X → W} {d₂ : X → ℝ}

theorem columns_of_family {U : Reader (A × Tag.Bits)}
    (Φ : Reference.Family v.K Z f₀ (fun _ => U) F T)
    (h : ∀ᶠ i in (𝓝[{x | f₀ x = 0}] (0:X)), Spherical.Physical Q D' C (F i) (Φ.field i) (k i) (d₂ i))
    (ho : ∀ᶠ i in (𝓝[{x | f₀ x = 0}] (0:X)), Spherical.SignedLaw (Φ.field i))
    (ht : Tendsto Φ.field (𝓝[{x | f₀ x = 0}] (0:X)) (𝓝 (normalizedLaw Q)))
    (hd : Tendsto d₂ (𝓝[{x | f₀ x = 0}] (0:X)) (𝓝 Δ))
    (hp : Spherical.PointLimit (𝓝[{x | f₀ x = 0}] (0:X)) k (normalizedKernel Q))
    (hb : Spherical.KernelBound (𝓝[{x | f₀ x = 0}] (0:X)) k)
    (ha : Spherical.Heights (𝓝[{x | f₀ x = 0}] (0:X)) k d₂ Q Δ) :
    Columns (𝓝[{x | f₀ x = 0}] (0:X)) Q Δ v U Φ.field d₂ Φ.letter F T := by
  refine ⟨?_,⟨k,D',C,h,hp,hb,ha⟩,ho,ht,hd⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:X) Φ.positive)] with x hx hball
  exact Φ.realizes x (by simpa using hball) hx

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
