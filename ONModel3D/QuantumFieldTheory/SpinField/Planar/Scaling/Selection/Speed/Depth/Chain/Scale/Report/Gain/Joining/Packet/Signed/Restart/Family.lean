module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Scene

/-! Choose the common floor and all signed moving readers before the moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

open Joining.Packet.Restart (Stable Approx entry approx signed_stable)

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}

open Letter.Packet.Sensor (step Approaches)
open Letter.Packet.Field.Annulus (within beyond band)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {q : Letters A}

structure Bundle (μ : FieldLaw 2) (Δ : ℝ) (K : Channel (width m) A) (q : Letters A)
    (β : Group3 →* Equiv.Perm A) (U W : Reader A) (a u κ δ : ℝ) : Prop where
  base : Spectrum.Base β K q
  conformal : ConformalLaw μ Δ
  signed : Spherical.SignedLaw μ
  fixed : Stable μ Δ K q β U W a u κ δ

def Bundle.scene (h : Bundle μ Δ K q β U W a u κ δ) {R : Spacing}
    (hw : 2 < (width m:ℝ)) (hm : a + 2*R.val < u) (hn : u < 1/2)
    (hs : Recovery.Separation.Conditional μ (within 0 R.val) (beyond 0 R.val) (band 0 R.val)) :
    Scene h.base R κ :=
  ⟨μ,Δ,W,a,u,hw,h.fixed.actual,hm,hn,h.fixed.floor,h.conformal,h.signed,hs,
    h.fixed.equivariant,h.fixed.contract⟩

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {I : Type*} {l : Filter I} {P₁ : I → FieldLaw 2} {d : I → ℝ} {q₁ : I → Letters A}

theorem family (hi : Meet.Mixing.Interior K) (hk : Symmetry.Compatible β K)
    (hc : Symmetry.Cell K) (hu : Meet.Restart.Tight U) (he : Turns β U)
    (hm : Margin K a) (ha : 0 < a) (hau : a ≤ u) (hu' : u < 1/2)
    (hw : Approaches μ (fun n => (step Δ K)^[n] U) W)
    (hn : Near μ U δ W) (hr : Meet.Restart.Regular U)
    (hν : Tendsto P₁ l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ))
    (hL : ∀ᶠ i in l, ∃ H T, Realization K U H T (P₁ i) (q₁ i))
    (hT : ∀ᶠ i in l, ConformalLaw (P₁ i) (d i) ∧ Spherical.SignedLaw (P₁ i) ∧
      Trial (P₁ i) (d i) K β U δ) :
    ∃ κ > (0:ℝ), ∃ V : I → Reader A, Approx l P₁ d K U V ∧
      ∀ᶠ i in l, Bundle (P₁ i) (d i) K (q₁ i) β U (V i) a u κ δ := by
  obtain ⟨κ,hκ,hf⟩ := K.positive
  let B (i : I) (V : Reader A) := Bundle (P₁ i) (d i) K (q₁ i) β U V a u κ δ
  have hb : ∀ᶠ i in l, ∃ V, B i V := by
    filter_upwards [hL,hT,entry hw hn hr hν hd] with i hi' ht hb'
    obtain ⟨H,T,h⟩ := hi'
    obtain ⟨hμ,ho,htr⟩ := ht
    obtain ⟨V,hv⟩ := signed_stable h hμ ho hi hk hc hu he hm ha hau hu' hκ hf htr hb'
    have hs := Joining.symmetric h (β := β) hk (he.symmetric (ho.transform_ae hμ))
    exact ⟨V,⟨h.letter.shift,Meet.Reading.Reverse.positive h.letter.fixed,hs,hi,hk,h.letter.fixed⟩,
      hμ,ho,hv⟩
  let V := fun i => if h : ∃ V, B i V then h.choose else U
  have hv : ∀ᶠ i in l, B i (V i) := hb.mono fun i h => by
    rw [show V i = h.choose from dite_eq_left h]
    exact h.choose_spec
  refine ⟨κ,hκ,V,approx hw hn hr hν hd ?_,hv⟩
  filter_upwards [hv,hT] with i h h'
  exact h.fixed.signed_test h.conformal h.signed hi hk hu he h'.2.2

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
