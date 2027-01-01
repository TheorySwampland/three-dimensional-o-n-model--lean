module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Color

/-! Strong symmetry holds on the original nearby attracting
branch. All normal observations pass through its norm limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Filter
open Recovery.Letter
open Restart.Symmetry (Group3 bits)
open Slot (Mass Room)
open Letter.Period.Magnetic
open scoped Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u γ Δ σ : ℝ} {m : ℕ} {η : Wide}
    {S : Report.Step F u Δ σ m A Θ} {ρ : Group3 →* Equiv.Perm A}

theorem limit (h : Room F u S.η γ) {Y Z : A → Mass F u} {x : Table.Map F.Tone}
    (hw : Rotates ρ S.weights) (hp : Plain ρ S.mark) (hy : Strong ρ S.η Y)
    (hc : Turn.Compresses S.η S.op x)
    (hl : ∀ g i, Cube.action (motion g) (S.op.leg i x) = S.op.leg i x)
    (ht : Tendsto (fun n => (S.action (Initial.Orbit.project ρ) x)^[n] Y) atTop (𝓝 Z)) :
    Strong ρ S.η Z := by
  let V := fun n => (S.action (Initial.Orbit.project ρ) x)^[n] Y
  have hv (n : ℕ) : Strong ρ S.η (V n) := by
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [show V (n+1) = S.action (Initial.Orbit.project ρ) x (V n) by
        unfold V; rw [Function.iterate_succ_apply']]
      exact project ρ _ S.protect (fun g => update S ρ g x (V n) h (combined hp ih hc hl g) hw)
  intro g a T ht' hT
  have h₁ := (T.continuous.tendsto _).comp
    (((Cube.action g).continuous.tendsto _).comp (tendsto_pi_nhds.mp ht (ρ g a)))
  have h₂ := (T.continuous.tendsto _).comp (tendsto_pi_nhds.mp ht a)
  exact tendsto_nhds_unique h₁ (h₂.congr fun n => (hv n g a T ht' hT).symm)

variable (h : Room F u η γ) (c : Slot.Placement F u) (a : ℝ)
    {S₀ : Report.Step F u Δ σ m (A × Tag.Bits) Θ}
    {U₀ : Table.Map F.Tone → A × Tag.Bits → Mass F u}
    {Y₀ : A × Tag.Bits → Mass F u}

theorem fixed_along (he : S₀.η = η)
    (hu : S₀.Branch (Initial.Orbit.project (bits ρ)) Y₀ U₀)
    (hs : Stationary.Stable S₀ (Initial.Orbit.project (bits ρ)) Y₀
      (Letter.Period.Magnetic.Recovery.Local.Start.initial h c a Δ) U₀)
    (hw : Rotates (bits ρ) S₀.weights) (hm : S₀.mark = Tag.mark)
    (o : F.Tables) (hl : S₀.op.leg = h.phi c o) :
    ∀ᶠ x in 𝓝 S₀.op.base, Turn.Compresses η S₀.op x → Strong (bits ρ) η (U₀ x) := by
  subst η
  filter_upwards [Cube.attraction hu hs] with x hx hc
  exact limit h hw (hm.symm ▸ plain ρ) (strong_seed ρ h c a Δ) hc (leg h c o hl) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
