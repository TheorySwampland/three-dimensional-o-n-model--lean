module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Response

/-! Transport the contact series and the two finite endpoint sets on the whole real neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
local notation "R" => raw F o η x
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (Z : Motor F T d o) (v : ℝ → Fin d → ℝ)
    (ha : Ample F T F.bound) (hf : Fit F)
open Transfer.Shell (Root)
open Start.Contact (Key move moveEquiv)
local notation "H" => F.halo T Z.density Z.density_weight Z.zeroth Z.zeroth_weight
local notation "K₀" => F.contactTerm T Z.dual Z.dual_weight H Z.near
  Z.near_weight Z.zeroth Z.first Z.zeroth_weight Z.first_weight
local notation "U" => Z.soft.form
local notation "tip₀" => (fun τ p (k : Key G d) => Seam.Tip.response T (Prod.fst k) (Prod.snd k)
  (Start.Contact.drive Z e v k τ) (R τ) p)

include ha hf

theorem single_tip :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ (p : Root) (k : Key G d),
      tip₀ τ p k = v τ k.2 *
        (K₀ (some (Start.Contact.move e.ends k.1))).form (R τ) (Transfer.Shell.root p,k.2) * U (R τ) () := by
  have hr : G.ratio = F.ratio := by simp only [Frame.ratio,e.period,e.long]
  filter_upwards [endpoint e Z ha hf,Start.Contact.drive_form Z e v] with τ h₁ h₂ p k
  unfold Seam.Tip.response
  refine ((h₁ (Transfer.Shell.root p) (Start.Contact.move e.ends k.1) k.2 (v τ k.2)).congr_fun
    fun n => ?_).tsum_eq
  simp only [Seam.Tip.sample,Seam.Tip.target]
  rw [h₂ k,
    Start.Contact.output_move e.period e.long e.ends,Start.Contact.sign_move,hr]
  rfl

theorem counterterm :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ p : Root,
      ∑ k : Key G d, tip₀ τ p k =
        ∑ b : Start.Contact.End F, ∑ i, v τ i *
          (K₀ (some b)).form (R τ) (Transfer.Shell.root p,i) * U (R τ) () := by
  filter_upwards [single_tip e Z v ha hf] with τ h₁ p
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (Start.Contact.moveEquiv e.ends)]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => h₁ p (b,i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
