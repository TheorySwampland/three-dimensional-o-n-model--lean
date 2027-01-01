module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Row

/-! Carry covariance through the actual finite iteration on a fixed
real chart. The raw update is used only between two equalities of
exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Filter
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field.Symmetry (Compatible)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u γ Δ σ : ℝ}
    {η : Wide} {m : ℕ} (ρ : Group3 →* Equiv.Perm A)
    (h : Room F u η γ) (o : F.Tables)

def Fixed (V : A → Mass F u) : Prop :=
  ∀ g a, Same h o (action g (V (ρ g a))) (V a)

variable (S : Report.Step F u Δ σ m A Θ) {ρ}
    {K : Reference.Channel (width m) A} {x : Table.Map F.Tone}
    {h : Room F u S.η γ} {o}
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o S.η.width))
    (hp : Preserves F (Flow.value F.cost F.period_pos o S.η.width))
    (hk : S.weights.Realizes K S.mark S.r) (hb : Compatible ρ K)
    (hc : 1 < S.clearance)
    (hr : ∀ V, Full.Step.normalized ρ S.η V → Gap.Release.Colors h o S x V)
    {Y Z : A → Mass F u} (hy : Full.Step.normalized ρ S.η Y) (hf : Fixed ρ h o Y)

include hi hp hk hb hc hr hy hf

theorem next_fixed :
    Fixed ρ h o (S.action (Initial.Orbit.project ρ) x Y) := by
  intro g a
  have he := action_step S hi hp hk hb hc hy (hr Y hy)
  exact (Same.push hp g⁻¹ (he _)).trans ((turn_update S hk hb g hi Y a).trans
    ((update_same S hi K (Y := letter ρ action g Y) (Z := Y) (hf g) a).trans (he a).symm))

theorem limit_fixed (ht : Tendsto
    (fun n => (S.action (Initial.Orbit.project ρ) x)^[n] Y) atTop (𝓝 Z)) :
    Fixed ρ h o Z := by
  let V := fun n => (S.action (Initial.Orbit.project ρ) x)^[n] Y
  have hv (n : ℕ) : Full.Step.normalized ρ S.η (V n) ∧ Fixed ρ h o (V n) := by
    induction n with
    | zero => exact ⟨hy,hf⟩
    | succ n ih =>
      rw [show V (n+1) = S.action (Initial.Orbit.project ρ) x (V n) by
        unfold V; rw [Function.iterate_succ_apply']]
      exact ⟨Full.Step.normalized_action S ρ _ _,next_fixed S hi hp hk hb hc hr ih.1 ih.2⟩
  intro g a O hO
  have h₁ := ((probe h o O).continuous.tendsto _).comp
    (((action g).continuous.tendsto _).comp (tendsto_pi_nhds.mp ht (ρ g a)))
  have h₂ := ((probe h o O).continuous.tendsto _).comp (tendsto_pi_nhds.mp ht a)
  exact tendsto_nhds_unique h₁ (h₂.congr fun n => ((hv n).2 g a O hO).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
