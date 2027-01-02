module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Activation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Embed

/-! On a register without additional letters the weighted spherical image gives the same physical measurement as the original graph in that chart. -/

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

open Shield.Frontier.Letter.Activation (Label Record)
open Shield.Frontier.Letter.Activation.Route.Trace
  (State nest measurable_nest forget measurable_forget Kernels record tracked measurable_tracked)
open Shield.Frontier.Letter.Activation.Record
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η b χ : Wide} {B₀ : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r χ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η χ B₀ C K)
    {L δ : ℝ} {M X : Finset Site}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (ha : η.val < b.val) (hb : b.val < χ.val)

local notation "bare" => row Z₀ b₀ z P ha hb
local notation "entry₀" => unmarkedGraph Z₀ b₀ z P ha hb

open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (Room Budget localFactor measurable_localFactor)
open Shield.Frontier.Letter.Activation.Record.Arc

variable {F₀ : Frame κ} {M₀ : Model F₀} {j : ℕ} {a : Wide} {c : ℝ}
    (h : Room M₀ F u r X n (Slot.scale F₀ j))
    (e : Budget M₀ F n (Slot.scale F₀ j) a b c)
    (q₀ : Spherical.Atlas.Space) (hq : ‖q₀‖ = 1)
    {f : ℝ → Table.Map (Surface.State I Z M₀ n)}
    {R : Reading (Surface.State I Z M₀ n)}
    {y : ℝ → ℂ}

def measured (v : N (Shield.Frontier.Letter.Activation.Label.State I Z F u r X)) :
    N (Surface.State I Z M₀ n) :=
  Surface.map (h.place q₀ hq) (localFactor c) a b
    (h.measurable_place q₀ hq) (measurable_localFactor c) (h.ratio_bound e q₀ hq) v

include d in
theorem measured_value (hf : AnalyticAt ℝ f 0)
    (hR : ∀ j, R a j = Arc.coeff 0 f j)
    (hℓ : l ≤ 𝓝 0) (hm : M ⊆ Z₀.zone) (ht : Z₀.Disk δ L) (hx : X ⊆ Z₀.zone)
    (hy : ∀ᶠ t : ℝ in l, y t = divided R a (fun j =>
      measured h e q₀ hq (slot Z₀ b₀ z P ha hb t M X j)) X.card t) :
    ∀ᶠ t : ℝ in l, (t:ℂ)^X.card * y t =
      ↑(N.eval _ (entry₀ M t X) (outside Z₀.zone (h.pull e q₀ hq (f t)))) := by
  have hs := (row_near Z₀ b₀ z P d ha hb hm ht).filter_mono hℓ
  have hr := (Surface.Extension.sums hf hR).filter_mono hℓ
  filter_upwards [hy,hs,hr] with t hy' hs' hr'
  let A := Surface.map (I := I) (Z := Z) (h.place q₀ hq) (localFactor c) a b
    (h.measurable_place q₀ hq) (measurable_localFactor c) (h.ratio_bound e q₀ hq)
  have h₁ := transport A (x := slot Z₀ b₀ z P ha hb t M X) (m := X.card) (T := R)
    (θ := a) (f := f t) (fun _ hj => slot_order Z₀ b₀ z P ha hb hm hj)
      (slot_summable Z₀ b₀ z P ha hb (hs' _ hx)) (fun _ => hr' _)
  rw [slot_sum Z₀ b₀ z P ha hb (hs' X hx)] at h₁
  rw [hy']
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
