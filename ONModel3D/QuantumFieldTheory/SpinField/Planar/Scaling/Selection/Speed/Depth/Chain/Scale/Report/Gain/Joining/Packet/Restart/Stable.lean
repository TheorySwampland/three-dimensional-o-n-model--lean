module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Recovery

/-! Use one further update as representative to retain the prescribed channel floor at every field configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


open Letter.Packet.Sensor (Approaches step)
open UniqueCFT.Report (Law)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {T : Table A} {H : Source}

structure Stable (μ : FieldLaw 2) (Δ : ℝ) (K : Channel (width m) A) (q : Letters A)
    (β : Group3 →* Equiv.Perm A) (U W : Reader A) (a u κ δ : ℝ) : Prop where
  actual : Realizes μ Δ K q W a
  floor : ∀ ω b, κ ≤ (W.law ω).mass b
  near : Near μ U δ W
  equivariant : Symmetry.Almost β μ W
  contract : Contraction μ u β (G Δ K W)
  limit : Approaches μ (fun n => (step Δ K)^[n] U) W

theorem stable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] (h : Realization K U H T μ q) (hμ : ConformalLaw μ Δ)
    (ho : Interaction.OrthogonalLaw μ) (hi : Meet.Mixing.Interior K)
    (hk : Symmetry.Compatible β K) (hc : Symmetry.Cell K)
    (hu : Meet.Restart.Tight U) (he : Turns β U) (hm : Margin K a)
    (ha : 0 < a) (hau : a ≤ u) (hu' : u < 1/2)
    (hκ : 0 < κ) (hf : ∀ x b, κ ≤ (K.rule x).mass b)
    (ht : Trial μ Δ K β U δ) (hb : Basin μ Δ K U δ) :
    ∃ W, Stable μ Δ K q β U W a u κ δ := by
  have ha' := hau.trans_lt hu'
  obtain ⟨hs,hn⟩ := hb.iterates hμ ho hi hk hu he hm ha' ht
  have hq := (continuous_entries.tendsto q).comp h.sample
  rw [h.letter.table] at hq
  obtain ⟨P,hP,hL⟩ := realize hμ hi h.letter ha ha' hm hu hs fun V x =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hq V) x
  let W := step Δ K P
  have hw : Approaches μ (fun n => (step Δ K)^[n] U) W := by
    filter_upwards [hP.fixed,hL] with ω hω hl
    intro b
    unfold W
    rw [← hω]
    exact hl b
  have hf' (ω b) : κ ≤ (W.law ω).mass b := Law.bind_lower _ K.rule hf b
  have hp : Realizes μ Δ K q W a := by
    refine ⟨ha,ha',hm,hm.step (hP.inside.tight ha'.le) Δ,⟨κ,hκ,hf'⟩,hw.equal ?_,?_⟩
    · simpa only [Function.iterate_succ_apply'] using hw.step_limit hμ K
    exact (Letter.Packet.Sensor.push hi hμ P).trans ((congrArg K.push hP.draw).trans h.letter.fixed)
  have hU : Symmetry.Covariant β U := he
  have he' := Symmetry.limit hμ (transform_ae hμ ho) (hU.iterate hi hk Δ) hw
  exact ⟨W,hp,hf',hn W hw,he',hp.contraction hμ ho he' hk hc ht (hn W hw) hau hu',hw⟩

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
