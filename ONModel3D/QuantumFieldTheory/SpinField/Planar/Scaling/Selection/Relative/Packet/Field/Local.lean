module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference.Law

/-! For each selected alphabet and probe family the same interior
region works at all sufficiently large odd block widths. The actual
stationary table comes from a fixed reader on that region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory NonGaussian Filter Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d : ℝ} {g : J → RealTest}

theorem local_reader (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hl : (Meet.Restart.joint hν S p μ c).NeBot) (h : Tag.Fits ν ε f R e d)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ)
    (hg : ∀ j x, 3/8 < ‖x‖ → g j x = 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ ∀ᶠ m : ℕ in atTop, ∀ freq z t : ℝ,
      let K := Omit.channel ψ f R e freq g m z t
      let U := reader h ψ freq
      let π := μ.map (fun ω => c.val • ω)
      Omit.Adjacent h ψ freq g m z t (Meet.Restart.joint hν S p μ c) →
      ∀ T u, Stationary K T u →
        (∀ V x, Tendsto (fun n => entries (K.push^[n] (U.sensor.draw π)) V x)
          atTop (𝓝 (T V x))) →
        ∃ W, Realizes π Δ K u W a ∧
          Sensor.Approaches π (fun n => (Sensor.step Δ K)^[n] U) W := by
  obtain ⟨a,ha,ha',hm⟩ := margin h hψ hg
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [hm] with m hm freq z t
  intro K U π hadj T u ht hT
  exact realize (Sphere.conformal_map hΔ c.val) Omit.interior ht ha ha'
    (hm freq z t) (tight h freq hψ.interior) (masked hν hS hp hμ hΔ hl hψ.interior hadj) hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
