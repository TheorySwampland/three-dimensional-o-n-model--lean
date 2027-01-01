module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Valid

/-! Apply the signed trial of a normalized arc to obtain the moving reader family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

open Letter.Packet.Sensor (step Approaches)
open Restart (Approx)
open Signed.Restart (Bundle)
open Equator.Rigid (normalizedLaw)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {Q : FieldLaw 2} {Δ τ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {U : Reader A} {c : Spacing} {ψ : RealTest}
    {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {P : I → FieldLaw 2} {d : I → ℝ} {q : I → Letters A}

theorem SignedValid.family (h : SignedValid Q Δ c ψ v.U.letter U v.K τ)
    {r : ℝ} (hτ : τ < r) (hc : v.K.cell = (box m).erase 0)
    (hu : Meet.Restart.Tight (rebase Q c U)) (he : Turns v.U.letter (rebase Q c U))
    (hr : Meet.Restart.Regular U)
    (hw : Approaches (normalizedLaw Q) (fun n => (step Δ v.K)^[n] (rebase Q c U)) v.W)
    (hn : ∀ a > τ, Near (normalizedLaw Q) (rebase Q c U) a v.W)
    (hP : Tendsto P l (𝓝 (normalizedLaw Q)))
    (hA : Spherical.Cell.SignedArc l Q Δ (probe Q c ψ) P d)
    (hL : ∀ᶠ i in l, ∃ H T, Realization v.K (rebase Q c U) H T (P i) (q i)) :
    ∃ δ ∈ Set.Ioc τ r, ∃ κ > (0:ℝ), ∃ V : I → Reader A, Approx l P d v.K (rebase Q c U) V ∧
      ∀ᶠ i in l, Bundle (P i) (d i) v.K (q i) v.U.letter (rebase Q c U) (V i) v.a v.u κ δ := by
  obtain ⟨a,ha,ht⟩ := h
  have htrial := ht l P d hA hP
  obtain ⟨hd,_,k,G,_,_,_,hgo⟩ := hA
  have hk : Symmetry.Compatible v.U.letter v.K := by
    intro g
    rw [← v.sites g]
    exact v.U.rule g
  have hδ := lt_min ha hτ
  refine ⟨min a r,⟨hδ,min_le_right _ _⟩,Signed.Restart.family v.interior hk (Symmetry.Cell.of_erase hc) hu he
    v.actual.margin v.actual.room v.room.le v.narrow hw (hn _ hδ)
    (Restart.regular_rebase Q c hr) hP hd hL ?_⟩
  filter_upwards [htrial,hgo] with i hi hi'
  refine ⟨hi'.2.1.covariance,hi'.2.2,fun X Y hx hy h₁ h₂ => hi X Y hx hy ?_ ?_⟩
  · exact lt_of_lt_of_le h₁ (min_le_left _ _)
  exact lt_of_lt_of_le h₂ (min_le_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
