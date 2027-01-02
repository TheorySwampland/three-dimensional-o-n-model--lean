module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Half

/-! Restrict the scalar reading to the original full-depth regime without changing any price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j C k : ℕ} {c : Site}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {hν : IsFreeBoundaryState betaChi ν} {l : Filter ℕ} {w : ℕ → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

theorem Half.scalar (h : Half hν hc l w U V) : Scalar hν hc l w U V := by
  intro k G hG
  obtain ⟨N₀,hn⟩ := h k G hG
  refine ⟨N₀,?_⟩
  intro N hN ε he
  filter_upwards [hn N hN ε he] with C ⟨σ,hσ,H,hH,hr⟩
  refine ⟨σ,hσ,H,hH,?_⟩
  intro M hM D hD
  filter_upwards [hr M hM D hD] with s hs j S hb x y hx hy c hl hu hv
  exact hs hb x y hx hy c ((pow_le_pow_right₀ (Nat.one_le_cast.mpr (width_pos m))
    (Nat.div_le_self j 2)).trans hl) hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection
end
