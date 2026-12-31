module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Arc

/-! Along the stationary branch the physical letters supply all the row
estimates with one constant chosen before the curve parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Acceleration.Start (Source)
open Network.Flow.Slot (Mass)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Initial
open scoped Topology Classical

namespace Shrink

variable {κ A Θ V : Type} [Fintype A] [Fintype Θ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {u v Δ σ : ℝ} {m : ℕ} {θ : Wide}
    {D : Step F u Δ σ m A Θ} {ρ : Group3 →* Equiv.Perm A}
    {Y : A → Mass F u} {U : Table.Map F.Tone → A → Mass F u}

theorem stationary_rows (n : ℕ) (h : u < 1/2) (hp : 1 ≤ F.protect)
    (hd : D.Branch (Orbit.project ρ) Y U) (he : D.η = θ)
    (g : ℝ → Table.Map F.Tone) (h₀ : g 0 = D.op.base) (ha : AnalyticAt ℝ g 0)
    (S : Source F v (Slot.scale F n).val θ (Sheet Site V))
    (L : V →L[ℝ] Space F ((Slot.scale F n).val/2) (Slot.scale F n).val {0})
    (J : A → V →L[ℝ] Space F ((Slot.scale F n).val/2) (Slot.scale F n).val {0})
    (hs : ∀ x, S.column x = L.comp (Bundle.get (fun _ => V) x))
    (hj : ∀ w, ∑ a, J a w = L w) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), Rows S (along J)
      (fun _ i => push n h hp θ (U D.op.base i))
      (fun _ i => push n h hp θ (U (g t) i)) (rowPrice L J C) C t := by
  subst θ
  obtain ⟨D₀,hD₀,hg⟩ := arc_bound h₀ ha
  obtain ⟨C,hC,hc⟩ := branch n h hp hd g (h₀ ▸ ha.continuousAt.tendsto) hD₀ hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with t ht
  exact uniform_rows L J _ _ hs hj hC.le ht.1 ht.2.1 ht.2.2

end Shrink

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
