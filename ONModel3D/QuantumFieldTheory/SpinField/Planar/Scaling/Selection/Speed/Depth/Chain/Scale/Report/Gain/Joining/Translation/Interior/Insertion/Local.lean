module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Clip

/-! Recover a marked reading on the original chart from the local activation, with the inactive letters kept in the frozen factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion

open Finset Filter Network Network.Flow MeasureTheory
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (tensor)
open scoped Classical Topology

variable {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {T : Reading W} {θ : Wide} {m n : ℕ} {t : ℝ} {l : Filter ℝ}

set_option maxHeartbeats 800000

open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Route.Trace
  (State nest measurable_nest forget measurable_forget)
open Acceleration.Start.Local (clip measurable_clip)

variable {κ I Z : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    (hx : X ⊆ Y)
variable {J : Type} [Fintype J] {B : J → Type} [∀ i, MeasurableSpace (B i)]
    {ψ : ∀ i, Label.State I Z F u r X × B i → W}
    {β : ∀ i, Label.State I Z F u r X × B i → ℝ}
    (hψ : ∀ i, Measurable (ψ i)) (hβ : ∀ i, Measurable (β i))
    (h₁ : ∀ i z, |β i z| ≤ 1)
    {v : ∀ i, ℝ → N (B i)} {f : ℝ → Table.Map W}
    {x : ℝ → ℕ → N (State I Z F u r X)} {y : ℝ → ℂ}

theorem local_real (hf : AnalyticAt ℝ f 0)
    (hT : ∀ j, T θ j = Shield.Frontier.Letter.Activation.Record.Arc.coeff 0 f j)
    (hℓ : l ≤ 𝓝 0)
    (ho : ∀ᶠ t in l, ∀ j < m, x t j = 0)
    (hs : ∀ᶠ t in l, Summable fun j => ‖t^j • x t j‖)
    (hy : ∀ᶠ t : ℝ in l, y t = divided T θ
      (fun j => batch hψ hβ h₁ (fun i => v i t)
        (N.reindex forget measurable_forget (x t j))) m t) :
    ∀ᶠ t : ℝ in l, (t:ℂ)^m * y t =
      ↑(N.eval _ (N.reindex forget measurable_forget
        (∑' j, t^j • N.reindex (nest hx) (measurable_nest hx) (x t j)))
        (outside Y (table hψ hβ h₁ v f t))) := by
  let p := fun t j => N.reindex forget measurable_forget (x t j)
  have hp : ∀ᶠ t in l, ∀ j < m, p t j = 0 := by
    filter_upwards [ho] with t ht j hj
    simp only [p,ht j hj,map_zero]
  have hq : ∀ᶠ t in l, Summable fun j => ‖t^j • p t j‖ := by
    filter_upwards [hs] with t ht
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) ht
    simpa only [p,map_smul] using
      N.reindex_bound forget measurable_forget (t^j • x t j)
  filter_upwards [hs,table_real hψ hβ h₁ hf hT hℓ hp hq hy] with t ht he
  rw [outside_sum hx ht]
  exact he

theorem local_continuous (hv : ∀ i, ContinuousAt (v i) 0) (hf : ContinuousAt f 0) :
    ContinuousAt (fun t => outside Y (table hψ hβ h₁ v f t)) 0 :=
  (outside Y).continuous.continuousAt.comp (table_continuous hψ hβ h₁ hv hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
