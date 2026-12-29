module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Fixed

/-! A common conull set suffices for the whole action, every
translation, and every finite centered reporting pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Reference Meet MeasureTheory Filter Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter.Restart.Symmetry
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}
    {φ : Group3 →* Equiv.Perm A} {U : Reader A}

variable {μ : FieldLaw 2} {Δ : ℝ} {X : ℕ → Reader A} {W : Reader A}

def Almost (φ : Group3 →* Equiv.Perm A) (μ : FieldLaw 2) (W : Reader A) : Prop :=
  ∀ᵐ ω ∂μ.toMeasure, ∀ g i a,
    (W.sensor.read (Omit.transform g ω) i).mass ((φ g).symm a) =
      (W.sensor.read ω (site g.1 i)).mass a

theorem limit (hc : ConformalLaw μ Δ)
    (hp : ∀ g, MeasurePreserving (Omit.transform g) μ.toMeasure μ.toMeasure)
    (hv : ∀ n, Covariant φ (X n)) (hw : Sensor.Approaches μ X W) :
    Almost φ μ W := by
  refine ae_all_iff.mpr fun g => ae_all_iff.mpr fun i => ?_
  filter_upwards [(hp g).quasiMeasurePreserving.ae (hw.shift hc i),
    hw.shift hc (site g.1 i)] with ω h₁ h₂
  intro a
  exact tendsto_nhds_unique ((h₁ ((φ g).symm a)).congr fun n => hv n g ω i a) (h₂ a)

theorem Almost.step (hw : Almost φ μ W) (hμ : ConformalLaw μ Δ) (hc : Mixing.Interior K)
    (hk : Compatible φ K) : Almost φ μ (Sensor.step Δ K W) := by
  filter_upwards [(Sensor.preserving hμ m).quasiMeasurePreserving.ae hw] with ω hω
  exact update hc hk Δ ω hω

variable [MeasurableSpace A] {q : Letters A}

theorem Compatible.of_cubic (C : Restart.Layer.Cubic Group3 K q)
    (hs : ∀ v, C.site v = site v.1) (hl : ∀ v, C.letter v = φ v) :
    Compatible φ K := by
  intro g x i a
  simpa only [hs,hl] using C.rule g x i a

theorem Almost.pattern (hw : Almost φ μ W) (C : Restart.Layer.Cubic Group3 K q)
    (hs : ∀ v, C.site v = site v.1) (hl : ∀ v, C.letter v = φ v) :
    ∀ᵐ ω ∂μ.toMeasure, ∀ g n (x : ↥(box n) → A),
      ∏ i : ↥(box n), (W.sensor.read (Omit.transform g ω) i.val).mass (C.pattern g n x i) =
        ∏ i : ↥(box n), (W.sensor.read ω i.val).mass (x i) := by
  filter_upwards [hw] with ω hω
  intro g n x
  refine Fintype.prod_equiv (C.index g n) _ _ fun i => ?_
  change (W.sensor.read (Omit.transform g ω) i.val).mass
    ((C.letter g).symm (x (C.index g n i))) =
      (W.sensor.read ω (C.site g i.val)).mass (x (C.index g n i))
  rw [hs,hl]
  exact hω _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
